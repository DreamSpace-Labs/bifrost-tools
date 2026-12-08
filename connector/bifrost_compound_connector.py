"""
Bifrost Graph Connector v0.5

Connects Maya objects, saved USD prims and geometry files to the inputs of Bifrost graphs, compounds and built-in nodes through reusable mapping presets. Python 3 only.

The standalone shelf installer copies this file to Maya's user scripts folder. Its shelf button runs:
    import bifrost_compound_connector
    bifrost_compound_connector.show()
Restart Maya to switch between installed copies.

The connector is this one file, in this order; each part after the session services opens with a banner:
  Session services     the saved-USD reader and the RenderSettings bridge's listeners
  Presets              source roles, picked addresses, the file format, validation
  Capture              Define Mapping reads a wired example graph
  Source selection     the objects, files and prims an artist picks
  Connection engine    scan, plan, apply, verify and recover; every scene edit
  Shared UI            labels, dialogs, the source selector and shared widgets
  Define Mapping tab   check targets and save presets
  Make Connections tab choose objects and graphs, then connect them
  Main window          the two tabs and show(), the shelf command's entry
"""

# Use whichever paired Qt binding this Maya provides: PySide6 with shiboken6, else PySide2 with shiboken2.
try:
    from PySide6 import QtCore, QtGui, QtWidgets
    from shiboken6 import wrapInstance, isValid
except ImportError:
    from PySide2 import QtCore, QtGui, QtWidgets
    from shiboken2 import wrapInstance, isValid
import maya.OpenMayaUI as omui
import maya.cmds as cmds
from copy import copy, deepcopy
from contextlib import contextmanager
from decimal import Decimal, InvalidOperation
from functools import partial
import json
import math
import os
from pathlib import Path
import re
import subprocess
import struct
import sys
import tempfile
from weakref import ref as weak_ref


PRESET_FOLDER = 'bifrost_compound_connector'  # Preset files live in this folder under Maya's user presets directory.
GRAPH_TYPES = ('bifrostGraphShape', 'bifrostBoard')
VALUE_TYPES = frozenset((
    'bool', 'char', 'uchar', 'short', 'ushort', 'int', 'uint', 'long', 'ulong',
    'float', 'double', 'string', 'Math::float2', 'Math::float3', 'Math::float4',
    'Math::double2', 'Math::double3', 'Math::double4', 'Math::float4x4', 'Math::double4x4',
))
MATRIX_ARRAY = 'array<Math::float4x4>'
OBJECT_ARRAY = 'array<Object>'
ARRAY_VALUE_TYPES = VALUE_TYPES - {'Math::float4', 'Math::double4'}
GEOMETRY_ATTRIBUTES = {'mesh': 'worldMesh[0]', 'nurbsCurve': 'worldSpace[0]'}
# A string input with one of these names suggests a file reader or writer, judged by name and type only; the Target
# list shows such a node only while its output is used.
FILE_NAME_PORTS = frozenset(('filename', 'file', 'file_name', 'file_path', 'filepath'))
# A role for a compound that takes either kind; its plug follows the shape the artist picks.
EITHER_GEOMETRY, EITHER_ATTRIBUTE = ['mesh', 'nurbsCurve'], 'geometry'
STOCK_USD_NODES = {'stage': 'BifrostGraph,USD::Stage,open_usd_stage', 'reader': 'BifrostGraph,USD::IO,read_usd_meshes',
                   'time': 'BifrostGraph,Core::Time,time', 'element': 'BifrostGraph,Core::Array,get_from_array'}
# A scene-local native adapter. Recognition checks its complete structure, never its instance name alone.
USD_TIME_PORTS = (('follow_timeline', 'bool', 'input'), ('fixed_time_code', 'float', 'input'),
                  ('time_code', 'float', 'output'))
USD_TIME_CONFIGURATION = 'DSUsdTimeConfiguration'
USD_TIME_NODES = {'clock': 'Core::Time::time', 'rate': 'Core::Constants::float',
                  'seconds_to_code': 'Core::Math::multiply', 'sample': 'Core::Logic::if'}
USD_TIME_EDGES = (
    ('rate.output', 'seconds_to_code.rate_value'), ('clock.seconds', 'seconds_to_code.scene_seconds'),
    ('seconds_to_code.output', 'sample.true_case'), ('.fixed_time_code', 'sample.false_case'),
    ('.follow_timeline', 'sample.condition'), ('sample.output', '.time_code'))
# Stock file readers: a geometry file the artist picks reaches an Object input through one of these at the graph
# root. Interfaces measured on Bifrost 3.2.0.8.
FILE_READERS = {
    'alembic': {'label': 'Alembic', 'extension': '.abc', 'definition': 'BifrostGraph,File::Geometry,read_Alembic',
                'frame': 'float', 'outputs': ('meshes', 'strands', 'points')},
    'bob': {'label': 'Bifrost object', 'extension': '.bob', 'definition': 'BifrostGraph,File::Geometry,read_Bifrost_object',
            'frame': 'long', 'outputs': ('out_objects',)},
    'vdb': {'label': 'OpenVDB', 'extension': '.vdb', 'definition': 'BifrostGraph,File::Geometry,read_OpenVDB',
            'frame': 'long', 'outputs': ('volumes', 'points')},
}
FILE_READER_CAST = 'BifrostGraph,Core::Type_Conversion,to_long'
READER_ORIGIN = 'DSConnectorReader'
READER_DEFINITIONS = {item['definition'] for item in FILE_READERS.values()} | {STOCK_USD_NODES['reader'], STOCK_USD_NODES['stage']}
# The Alembic schema each read_Alembic output delivers.
ALEMBIC_OUTPUTS = {'meshes': 'AbcGeom_PolyMesh', 'strands': 'AbcGeom_Curve', 'points': 'AbcGeom_Points'}
USD_FILE_EXTENSIONS = ('.usd', '.usda', '.usdc', '.usdz')
SAVE_USD_EDITS = 'Save the layer to use them in Bifrost.'
PUBLISH_USD_EDITS = 'Publish them to a file-backed USD layer to use them in Bifrost.'
NATIVE_FIXED_FIELDS = ('path', 'setOperation', 'active')
ON_OFF = (('true', 'On'), ('false', 'Off'))
# The Parameter Editor's conversion options in its order, with the defaults measured on Bifrost 3.2.0.8.
# Anything else on a mesh or curve is read inside the graph with nodes such as get_mesh_structure.
NATIVE_SETTINGS = {
    'mesh': (
        {'key': 'channels', 'label': 'Color Sets', 'default': '*'},
        {'key': 'componentTags', 'label': 'Component Tags', 'default': '*'},
        {'key': 'normalsPerPoint', 'label': 'Normals per point', 'default': 'true', 'choices': ON_OFF},
        {'key': 'normalsPerFaceVertex', 'label': 'Normals per face-vertex', 'default': 'true', 'choices': ON_OFF}),
    'nurbsCurve': (
        {'key': 'computeTangents', 'label': 'Tangents', 'default': 'true', 'choices': ON_OFF},
        {'key': 'computeLengths', 'label': 'Lengths', 'default': 'false', 'choices': ON_OFF},
        {'key': 'componentTags', 'label': 'Component Tags', 'default': '*'},
        {'key': 'tagConversionMode', 'label': 'Tag Mode', 'default': '0',
         'choices': (('0', 'From closest CV'), ('1', 'Between tagged CVs'))},
        {'key': 'sampleMode', 'label': 'Linear Sampling', 'default': '1', 'group': 'Curve Interpretation',
         'choices': (('0', 'CVs'), ('1', 'Segment multiplication'), ('2', 'Length'))},
        {'key': 'multiplier', 'label': 'Segment Multiplier', 'default': '1', 'number': True, 'when': ('sampleMode', '1'),
         'group': 'Curve Interpretation'},
        {'key': 'evenlySpaced', 'label': 'Evenly spaced', 'default': 'false', 'choices': ON_OFF, 'when': ('sampleMode', '1'),
         'group': 'Curve Interpretation'},
        {'key': 'targetSegLength', 'label': 'Target Segment Length', 'default': '1', 'number': True, 'when': ('sampleMode', '2'),
         'group': 'Curve Interpretation'},
        {'key': 'matchEnds', 'label': 'Match Ends', 'default': 'false', 'choices': ON_OFF, 'when': ('sampleMode', '2'),
         'group': 'Curve Interpretation'})}
# The Parameter Editor's group for a family's fields that name no group of their own.
NATIVE_SETTING_TITLES = {'mesh': 'Conversion Options', 'nurbsCurve': 'Strand Conversion Options'}
GRAPH_JSON_VERSIONS = ('100L',)  # The saved graph format the stored import fields were measured on.

RENDER_FIELDS = ('width', 'height', 'deviceAspectRatio')
RENDER_MARKER = 'dsConnectorRenderSettings'

RENDER_BOOTSTRAP = ('import bifrost_compound_connector as connector\n'
                    'connector.start_render_settings_service()\n')
# Scenes saved by earlier versions start the service under the connector's former module name.
LEGACY_RENDER_BOOTSTRAP = ('import dreamspace_bifrost_compound_connector as connector\n'
                           'connector.start_render_settings_service()\n')
# A fresh interpreter keeps dirty file-backed USD layers in Maya out of the saved-file read.
_RENDER_READ_SCRIPT = '''
import json, math, os, sys
request = json.load(sys.stdin)
sys.path[:] = request['paths']
from pxr import Ar, Sdf, Usd, UsdGeom, UsdRender
result = {'values': [None, None, None], 'prims': [], 'layers': []}
try:
    stage = Usd.Stage.Open(request['file'], load=Usd.Stage.LoadAll if request['inventory'] or request['prim'] else Usd.Stage.LoadNone)
    if stage:
        result['time_codes_per_second'] = stage.GetTimeCodesPerSecond()
    if stage and request['inventory']:
        mesh_details = request.get('mesh_details', False)
        if mesh_details:
            result.update(meshes={}, moving=[])
        for prim in stage.Traverse():
            path = str(prim.GetPath())
            result['prims'].append({'path': path, 'type': prim.GetTypeName(), 'render_settings': prim.IsA(UsdRender.Settings)})
            if request.get('property'):
                attr = prim.GetAttribute(request['property'])
                result['prims'][-1]['property_type'] = str(attr.GetTypeName()) if attr and attr.HasValue() else None
            if mesh_details:
                if prim.IsA(UsdGeom.Xformable) and UsdGeom.Xformable(prim).TransformMightBeTimeVarying():
                    result['moving'].append(path)
                if prim.IsA(UsdGeom.Mesh):
                    mesh = UsdGeom.Mesh(prim)
                    result['meshes'][path] = {'children': bool(prim.GetChildren()),
                        'points_change': mesh.GetPointsAttr().GetNumTimeSamples() > 1,
                        'topology_changes': max(mesh.GetFaceVertexCountsAttr().GetNumTimeSamples(),
                                                mesh.GetFaceVertexIndicesAttr().GetNumTimeSamples()) > 1}
    if stage and (request['inventory'] or request['prim']):
        result['cacheable'] = not stage.GetCompositionErrors()
        if request.get('property'):
            result['local_layers'] = sorted({layer.realPath for layer in stage.GetLayerStack() if layer.realPath})
        files = {layer.realPath for layer in stage.GetUsedLayers() if layer.realPath}
        files.add(request['file'])
        result['layer_revision'] = {}
        for filename in sorted({Ar.SplitPackageRelativePathOuter(f)[0] if Ar.IsPackageRelativePath(f) else f for f in files}):
            stat = os.stat(filename)
            result['layers'].append([filename, stat.st_mtime_ns, stat.st_size])
            result['layer_revision'][filename] = [stat.st_mtime_ns, stat.st_size, stat.st_ctime_ns, stat.st_dev, stat.st_ino]
    prim = stage.GetPrimAtPath(request['prim']) if stage and request['prim'] else None
    if prim:
        result['prim_type'] = prim.GetTypeName()
    if prim and prim.IsA(UsdRender.Settings):
        resolution = prim.GetAttribute('resolution')
        pair = resolution.Get() if resolution.GetTypeName() == Sdf.ValueTypeNames.Int2 else None
        if pair is not None and all(0 < int(v) <= 2147483647 for v in pair):
            result['values'][:2] = [int(pair[0]), int(pair[1])]
            aspect = prim.GetAttribute('pixelAspectRatio')
            pixel = aspect.Get() if aspect.GetTypeName() == Sdf.ValueTypeNames.Float else None
            if pixel is not None and math.isfinite(pixel) and pixel > 0:
                ratio = pair[0] / pair[1] * pixel
                if math.isfinite(ratio) and 0 < ratio <= 3.402823466e38:
                    result['values'][2] = ratio
except Exception as error:
    result['error'] = str(error)
print(json.dumps(result, allow_nan=False))
'''


def render_settings_query(filename, prim_path='/', inventory=False, mesh_details=False, property_name=None):
    """Inspect the saved composition outside Maya for capture, source selection and render settings."""
    if not os.path.isabs(filename):
        raise ValueError('Choose an absolute saved USD filename.')
    executable = Path(sys.executable)
    if not executable.name.lower().startswith('mayapy'):
        location = os.environ.get('MAYA_LOCATION')
        if not location:
            raise ValueError('Maya location is unavailable for the saved render-settings read.')
        executable = Path(location) / 'bin' / ('mayapy.exe' if os.name == 'nt' else 'mayapy')
    try:
        result = subprocess.run([str(executable), '-c', _RENDER_READ_SCRIPT],
                                input=json.dumps({'file': filename, 'prim': prim_path, 'paths': sys.path,
                                                  'inventory': inventory, 'mesh_details': mesh_details, 'property': property_name}),
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30,
                                # One USD worker thread, unless the environment sets USD's standard limit.
                                env=dict(os.environ, PXR_WORK_THREAD_LIMIT=os.environ.get('PXR_WORK_THREAD_LIMIT', '1')),
                                **({'creationflags': subprocess.CREATE_NO_WINDOW} if os.name == 'nt' else {}))
    except subprocess.SubprocessError as error:
        raise ValueError('The saved USD reader did not finish: ' + str(error)) from error
    if result.returncode:
        raise ValueError('The saved USD reader could not start: ' + result.stderr.strip()[-500:])
    document = json.loads(result.stdout.strip())
    values = document.get('values') if isinstance(document, dict) else None
    if not isinstance(values, list) or len(values) != 3:
        raise ValueError('The saved USD reader returned an invalid result.')
    return document


# Saved-USD reads shared by every engine in this Maya session. An entry is reused only while every layer that
# contributed to it keeps the size, dates and file identity recorded when it was read.
_SAVED_USD_READS = {}
_SAVED_USD_READ_LIMIT = 32


def _remember_saved_usd_read(key, value):
    _SAVED_USD_READS.pop(key, None)
    _SAVED_USD_READS[key] = value
    while len(_SAVED_USD_READS) > _SAVED_USD_READ_LIMIT:
        del _SAVED_USD_READS[next(iter(_SAVED_USD_READS))]


def read_render_settings(filename, prim_path):
    """Read only saved RenderSettings, including schema defaults; None requests a live Maya fallback. A read is reused
    while its layers are unchanged on disk."""
    if not filename or not prim_path:
        return (None, None, None)
    key = ('values', filename, prim_path)
    cached = _SAVED_USD_READS.get(key)
    if cached and usd_revision_matches(cached[0]):
        return cached[1]
    facts = render_settings_query(filename, prim_path)
    values = tuple(facts['values'])
    if not facts.get('error') and facts.get('cacheable') and facts.get('layer_revision'):
        _remember_saved_usd_read(key, (facts['layer_revision'], values))
    else:
        _SAVED_USD_READS.pop(key, None)
    return values


def read_saved_usd_inventory(filename, *, mesh_details=False, fresh=False, property_name=None,
                             subject='The saved USD file'):
    """Inventory the saved composition in the isolated reader, reusing an earlier read while its layers are unchanged.
    fresh rereads, and needs two reads that agree on every layer's revision."""
    key = ('inventory', filename, mesh_details, property_name)
    cached = _SAVED_USD_READS.get(key)
    if cached and not fresh and usd_revision_matches(cached['layer_revision']):
        return cached
    revision_before = cached['layer_revision'] if cached else None
    for _ in range(2):
        facts = render_settings_query(filename, inventory=True, mesh_details=mesh_details, property_name=property_name)
        if facts.get('error') or not facts['layers']:
            raise ValueError(subject + ' cannot be inspected: ' + (facts.get('error') or filename))
        if not fresh or revision_before == facts['layer_revision'] and usd_revision_matches(revision_before):
            break
        # A reload needs prim and timing facts read between matching revisions of every discovered layer.
        revision_before = facts['layer_revision']
    else:
        raise ValueError('The USD files changed during inspection. Try again when saving finishes.')
    if facts['cacheable']:
        _remember_saved_usd_read(key, facts)
    else:
        _SAVED_USD_READS.pop(key, None)
    return facts


def render_settings_nodes(commands, *names):
    """Discover bridge records, or revalidate a named bridge without enumerating every network in the scene."""
    result = []
    for node in query_list(commands.ls(*names, type='network', long=True)):
        if (commands.attributeQuery(RENDER_MARKER, node=node, exists=True)
                and commands.getAttr(node + '.' + RENDER_MARKER) == 1
                and all(commands.attributeQuery(attr, node=node, exists=True)
                        for attr in ('file', 'prim') + RENDER_FIELDS)):
            result.append(node)
    return result


def render_settings_choice(commands, node):
    filename, prim = commands.getAttr(node + '.file'), commands.getAttr(node + '.prim')
    source = commands.connectionInfo(node + '.file', sourceFromDestination=True)
    if source:
        proxy, _, attribute = source.partition('.')
        if attribute != 'filePath' or commands.nodeType(proxy) != 'mayaUsdProxyShape':
            return None
        return usd_stage_choice(query_list(commands.ls(proxy, long=True))[0], prim) if prim else None
    return usd_choice(filename, prim) if filename and prim else None


def render_settings_snapshot(commands, node):
    """A reusable bridge keeps its exact typed, locked outlets and only its declared Maya fallback feeders."""
    expected = {'file': 'string', 'prim': 'string', 'width': 'long', 'height': 'long', 'deviceAspectRatio': 'double'}
    if node not in render_settings_nodes(commands, node) or any(
            commands.getAttr(node + '.' + a, type=True) != kind for a, kind in expected.items()):
        raise ValueError('The render-settings bridge interface changed: ' + node)
    outlets = []
    for attribute in RENDER_FIELDS:
        plug = node + '.' + attribute
        source = commands.connectionInfo(plug, sourceFromDestination=True)
        if source not in ('', 'defaultResolution.' + attribute) or not commands.getAttr(plug, lock=True):
            raise ValueError('The render-settings outlet was edited outside the connector: ' + plug)
        outlets.append(source)
    return {'node': node, 'uuid': query_list(commands.ls(node, uuid=True))[0],
            'choice': render_settings_choice(commands, node), 'outlets': outlets}


def _set_render_outlet(commands, destination, fallback, source, value):
    """Derived values bypass Maya's command undo queue; the source edit remains the user's undo step."""
    from maya.api import OpenMaya as om
    selection = om.MSelectionList()
    selection.add(destination)
    plug = selection.getPlug(0)
    plug.isLocked = False
    try:
        modifier = om.MDGModifier()
        if source and value is not None:
            selection.add(source)
            modifier.disconnect(selection.getPlug(1), plug)
        elif not source and value is None:
            selection.add(fallback)
            modifier.connect(selection.getPlug(1), plug)
        modifier.doIt()
        if value is not None:
            if destination.endswith('.deviceAspectRatio'):
                plug.setDouble(value)
            else:
                plug.setInt(value)
    finally:
        plug.isLocked = True


def refresh_render_settings(commands, node, reader=read_render_settings, derived=True):
    """Change only the owned numeric outlets; failed reads retain live defaultResolution connections."""
    try:
        values = reader(commands.getAttr(node + '.file') or '', commands.getAttr(node + '.prim') or '')
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        values = (None, None, None)
        commands.warning('Render settings use Maya values: ' + str(error))
    for attribute, value in zip(RENDER_FIELDS, values):
        destination, fallback = node + '.' + attribute, 'defaultResolution.' + attribute
        source = commands.connectionInfo(destination, sourceFromDestination=True)
        if source and source != fallback:
            raise ValueError('An outside connection now drives the render-settings outlet: ' + destination)
        if derived:
            _set_render_outlet(commands, destination, fallback, source, value)
        else:
            if value is None:
                commands.connectAttr(fallback, destination)
            else:
                commands.setAttr(destination, value)
            commands.setAttr(destination, lock=True)


class RenderSettingsService:
    """Session-owned listeners, independent of the dialog, with no per-frame reads or graph edits."""

    def __init__(self):
        from maya.api import OpenMaya as om
        self.om, self.callbacks, self.nodes, self.busy = om, [], [], False
        self.source_keys = {}
        self.closed, self.pending = False, False

    def close(self):
        self.closed = True
        for identity in self.callbacks + self.nodes:
            try:
                self.om.MMessage.removeCallback(identity)
            except RuntimeError:
                pass  # Maya removes a node's callbacks when it deletes that node.
        self.callbacks, self.nodes = [], []

    def start(self):
        om = self.om
        self.callbacks = [om.MSceneMessage.addCallback(event, lambda *unused: self.refresh())
                          for event in (om.MSceneMessage.kAfterOpen, om.MSceneMessage.kAfterNew)]
        self.callbacks.extend(om.MEventMessage.addEventCallback(event, self.defer_refresh)
                              for event in ('Undo', 'Redo'))
        self.refresh()

    def defer_refresh(self, *unused):
        if self.pending or self.closed:
            return
        self.pending = True
        # Undo/Redo events still run inside Maya's operation. Qt schedules the rebuild after it completes,
        # including in a headless Qt host where Maya's idle-command queue is not serviced.
        QtCore.QTimer.singleShot(0, self.after_undo)

    def after_undo(self):
        self.pending = False
        if not self.closed:
            self.refresh(force=False)

    def refresh(self, force=True, changed_node=None):
        if self.busy or self.closed or self.om.MGlobal.isUndoing() or self.om.MGlobal.isRedoing():
            return
        self.busy = True
        try:
            for identity in self.nodes:
                try:
                    self.om.MMessage.removeCallback(identity)
                except RuntimeError:
                    pass
            self.nodes = []
            watched = {}
            keys = {}
            for node in render_settings_nodes(cmds):
                if not any(cmds.listConnections(node + '.' + attr, source=False, destination=True) for attr in RENDER_FIELDS):
                    continue
                watched.setdefault(node, set()).update(('file', 'prim'))
                source = cmds.connectionInfo(node + '.file', sourceFromDestination=True)
                upstream = None
                if source:
                    upstream, _, attribute = source.partition('.')
                    watched.setdefault(upstream, set()).add(attribute)
                try:
                    render_settings_snapshot(cmds, node)
                    identity = query_list(cmds.ls(node, uuid=True))[0]
                    keys[identity] = (cmds.getAttr(node + '.file'), cmds.getAttr(node + '.prim'), source)
                    if (force or self.source_keys.get(identity) != keys[identity]
                            or changed_node is not None and changed_node in (node, upstream)):
                        refresh_render_settings(cmds, node)
                except (RuntimeError, ValueError) as error:
                    cmds.warning('Render-settings refresh: ' + str(error))
            for node, attributes in watched.items():
                selection = self.om.MSelectionList()
                selection.add(node)
                self.nodes.append(self.om.MNodeMessage.addAttributeChangedCallback(
                    selection.getDependNode(0), self.changed, attributes))
                self.nodes.append(self.om.MNodeMessage.addNameChangedCallback(
                    selection.getDependNode(0), lambda *unused: self.refresh()))
            self.source_keys = keys
        finally:
            self.busy = False

    def changed(self, message, plug, other, attributes):
        om = self.om
        if (message & (om.MNodeMessage.kAttributeSet | om.MNodeMessage.kConnectionMade | om.MNodeMessage.kConnectionBroken)
                and plug.partialName(useLongNames=True) in attributes):
            self.refresh(force=False, changed_node=om.MFnDependencyNode(plug.node()).name())


_render_service = None


def shutdown_scene_services():
    global _render_service
    if _render_service is not None:
        _render_service.close()
        if getattr(cmds, '_ds_render_settings_service', None) is _render_service:
            del cmds._ds_render_settings_service
        _render_service = None


def start_render_settings_service():
    """Restore existing bindings only; a scene bootstrap is installed exclusively by a USD connection action."""
    global _render_service
    if not render_settings_nodes(cmds):
        return
    previous = getattr(cmds, '_ds_render_settings_service', None)
    if previous is _render_service and previous is not None:
        previous.refresh()
        return
    service = RenderSettingsService()
    try:
        service.start()
    except Exception:
        service.close()
        raise
    if previous is not None:
        previous.close()
    _render_service = cmds._ds_render_settings_service = service


# =====================================================================================================================
# Presets: source roles, the addresses of picked files and USD prims, the preset file format and its validation. It
# writes nothing to the scene; preset files are written only through PresetStore.
# =====================================================================================================================

def array_element_type(data_type):
    if isinstance(data_type, str) and data_type.startswith('array<') and data_type.endswith('>'):
        element = data_type[6:-1]
        return element if element in ARRAY_VALUE_TYPES else None


def fillable_type(data_type):
    """A type the connector fills from Maya: a value, a matrix or an Object, or an array of one; never a custom struct or enum."""
    return data_type in VALUE_TYPES or data_type in OBJECT_TYPES or bool(array_element_type(data_type))


def value_node_type(definition):
    # Namespaced value types have identities such as BifrostGraph,Core::Constants::Math,float3.
    return isinstance(definition, str) and definition.startswith(('BifrostGraph,Core::Constants,', 'BifrostGraph,Core::Constants::'))


def stock_usd_role(role):
    return role.get('kind') == 'usd_mesh_source'


def file_role(role):
    """An input the author fed from a stock file reader: it takes files of that reader kind, through the same output."""
    return role.get('kind') == 'geometry_file'


def geometry_families(role):
    """The Maya geometry a role's input takes: a native role's own, a stock USD reader's meshes, or what its reader
    output carries."""
    if geometry_role(role):
        return list(role['node_types'])
    if stock_usd_role(role):
        return ['mesh']
    if file_role(role):
        return {'meshes': ['mesh'], 'strands': ['nurbsCurve']}.get(role['output'], [])
    return []


def takes_geometry_sources(role):
    """A mesh or curve input: a Maya object, a USD mesh prim or an Alembic or BOB file, one at a time."""
    return geometry_role(role) or stock_usd_role(role)


def maps_mesh_slot(preset, role):
    return any('slot_index' in mapping for mapping in preset['mappings'] if mapping['source'] == role['id'])


def file_readers_for(role, preset=None):
    """The reader kinds whose files a role takes."""
    if role.get('element_layout'):
        return ()
    if file_role(role):
        return (role['reader'],)
    return ('alembic', 'bob') if takes_geometry_sources(role) and not (preset and maps_mesh_slot(preset, role)) else ()


def usd_object_role(role):
    """An object the compound reads only through its USD pair of inputs; it has no Maya mappings."""
    return role.get('kind') == 'usd_object'


USD_ATTRIBUTE_READER = 'BifrostGraph,USD::Attribute,get_usd_attribute_value'


def usd_reader_value_type(usd_type):
    """Exact Bifrost carriers for the USD property types the stock reader exposes."""
    if not isinstance(usd_type, str):
        return None
    array = usd_type.endswith('[]')
    name = usd_type[:-2] if array else usd_type
    kind = {'bool': 'bool', 'uchar': 'uchar', 'int': 'int', 'uint': 'uint', 'int64': 'long',
            'uint64': 'ulong', 'half': 'float', 'float': 'float', 'double': 'double',
            'string': 'string', 'token': 'string', 'asset': 'string', 'matrix4d': 'Math::double4x4',
            'quatf': 'Math::float4', 'quatd': 'Math::double4'}.get(name)
    vector = re.fullmatch(r'(float|double)([234])', name)
    semantic = re.fullmatch(r'(?:point|vector|normal|color|texCoord)([234])([fd])', name)
    if vector:
        kind = 'Math::' + name
    elif semantic:
        kind = 'Math::' + ('float' if semantic[2] == 'f' else 'double') + semantic[1]
    return 'array<' + kind + '>' if array and kind else kind


def usd_attribute_role(role):
    return role.get('kind') == 'usd_attribute'


def render_settings_role(role):
    return role.get('kind') == 'render_settings'


def takes_usd_object(role):
    return 'usd' in role or render_settings_role(role) or usd_attribute_role(role)


def shared_usd_roles(preset, role):
    """The roles that address the same Stage input on the same target."""
    pair = role.get('usd')
    if pair is None:
        return ()
    return tuple(other for other in (preset or {}).get('sources', ()) if 'usd' in other and
                 (other['usd'].get('target'), other['usd']['stage']) == (pair.get('target'), pair['stage']))


def other_stage_users(choices, active):
    """The other prims that keep a shared Stage bound, including consumers omitted from the preset."""
    active_ids = {role['id'] for role, _ in active}
    users = []
    for role, route in choices:
        feed = route.get('prim_feed', {})
        if role['id'] not in active_ids and (route.get('prim') or feed.get('kind') == 'node' or feed.get('maya')
                                             or (route.get('time') or {}).get('kind') == 'managed'):
            users.append(' '.join(filter(None, (role.get('label') or role['usd']['prim'], route.get('prim')))))
        for port, sibling in route.get('siblings', {}).items():
            if sibling['value'] or sibling['kind'] == 'node' or sibling.get('maya'):
                users.append(sibling['value'] or port)
    return list(dict.fromkeys(users))


def override_stage_limits(shared, role, targets, pending=None):
    """Allowed picker stage and its consumers for each binding the override must respect."""
    limits = {}

    def require(stage, users):
        key = None if not stage else ('file:' + stage['file'] if stage['kind'] == 'file' else 'outliner:' + stage['proxy'])
        limits.setdefault(key, []).extend(users)

    if pending is not None:
        for peer in shared:
            if peer['id'] == role['id']:
                continue
            source = pending.get(peer['id'])
            pick = usd_pick(source)
            if pick:
                require(pick, [peer['label'] + ' ' + pick['prim']])
            elif source and peer.get('nodes', {}).get('shape') == 'camera' and usd_object_type(peer) == 'Camera':
                require(None, [peer['label'] + ' ' + scene_label(source)])
    for target in targets:
        routes = target.get('usd', {})
        if role['id'] in routes:
            choices = [(peer, routes[peer['id']]) for peer in shared if peer['id'] in routes]
            active = choices if pending is not None else [(role, routes[role['id']])]
            users = other_stage_users(choices, active)
            if users:
                require(routes[role['id']]['stage'], users)
    return limits


def usd_object_type(role):
    return 'RenderSettings' if render_settings_role(role) else role.get('usd', {}).get('prim_type', '')


def usd_files_only(preset, role):
    return (usd_attribute_role(role) or role.get('element_layout') or role.get('usd', {}).get('file_only')
            or any(peer['usd'].get('file_only') for peer in shared_usd_roles(preset, role)))


def usd_pair_role(role):
    """A Maya object a USD pair can belong to: a DAG object or a Maya value role, never geometry or a Bifrost output."""
    return 'nodes' in role or (role.get('kind') in ('value_source', 'value_collection', 'matrix_collection')
                               and role.get('provider', 'maya') == 'maya')


def collection_role(role):
    return role.get('kind') in ('matrix_collection', 'value_collection', 'geometry_collection', 'geometry_merge')


def value_role(role):
    return collection_role(role) or role.get('kind') in ('value_source', 'geometry_source', 'usd_mesh_source', 'geometry_file', 'render_settings', 'usd_attribute')


def geometry_role(role):
    return role.get('kind') in ('geometry_source', 'geometry_collection', 'geometry_merge')


def geometry_port_type(role):
    return OBJECT_ARRAY if role['kind'] == 'geometry_collection' else 'Object'


def usd_opener_read_only(commands, graph, node):
    try:
        if commands.vnnNode(graph, node, listConnectedNodes=True, connectedTo='read_only'):
            return None
        value = commands.vnnNode(graph, node, queryPortDefaultValues='read_only')
    except (RuntimeError, ValueError):
        return None
    return {'1': True, 'true': True, '0': False, 'false': False}.get(str(value).lower())


def usd_file_key(filename):
    """Canonical disk identity for the tree; each binding keeps its original path."""
    return os.path.normcase(os.path.realpath(filename))


def usd_choice(filename, path):
    return 'usd:' + json.dumps([filename, path], separators=(',', ':'))


def _choice_address(choice, prefix, label, count, valid=lambda address: True):
    """The nonempty strings a picked choice stores after its prefix, or None for another kind of choice."""
    if not isinstance(choice, str) or not choice.startswith(prefix):
        return None
    try:
        address = json.loads(choice[len(prefix):])
    except (ValueError, TypeError) as error:
        raise ValueError('Invalid {} selection.'.format(label)) from error
    if (not isinstance(address, list) or len(address) != count
            or any(not isinstance(item, str) or not item for item in address) or not valid(address)):
        raise ValueError('Invalid {} selection.'.format(label))
    return address


def usd_address(choice):
    address = _choice_address(choice, 'usd:', 'USD', 2, lambda address: address[1].startswith('/'))
    return tuple(address) if address is not None else None


def file_choice(path):
    """A file the artist picked; a frame sequence carries its four-hash token, as its reader reads it."""
    return 'file:' + json.dumps([path], separators=(',', ':'))


def file_address(choice):
    address = _choice_address(choice, 'file:', 'file', 1)
    return address[0] if address is not None else None


def path_role(preset, role):
    """A string input fed from one Maya attribute, such as a file node's fileTextureName. It also takes a file the
    artist picks, whose path the connector sets on the graph input."""
    mappings = [mapping for mapping in preset['mappings'] if mapping['source'] == role['id']]
    return (len(mappings) == 1 and mappings[0]['port_type'] == 'string' and role.get('provider', 'maya') == 'maya'
            and (role.get('kind') == 'value_source' or 'nodes' in role))


def path_check(choice):
    """A picked file for a string input: its full path, which must name an existing file."""
    path = file_address(choice)
    if path is None:
        raise ValueError('Choose a file.')
    if not os.path.isabs(path):
        raise ValueError('Choose a file by its full path: ' + path)
    if not os.path.isfile(path):
        raise ValueError('The file is missing: ' + path)
    return path


def file_reader_kind(path):
    return next((kind for kind, spec in FILE_READERS.items() if path.lower().endswith(spec['extension'])), None)


def file_sequence(path):
    """A picked BOB or VDB file whose name ends in four frame digits, beside another of the same name, is a sequence:
    its reader takes the name with #### and the scene frame picks the file."""
    if file_reader_kind(path) not in ('bob', 'vdb'):
        return path
    folder, name = os.path.split(path)
    match = re.fullmatch(r'(.*?)(\d{4})(\.[A-Za-z]+)', name)
    if not match:
        return path
    pattern = re.compile(re.escape(match.group(1)) + r'\d{4}' + re.escape(match.group(3)) + '$')
    try:
        siblings = [item for item in os.listdir(folder or '.') if pattern.match(item) and item != name]
    except OSError:
        return path
    return os.path.join(folder, match.group(1) + '####' + match.group(3)) if siblings else path


def sequence_files(path):
    """The files a picked file or sequence names now."""
    if '####' not in os.path.basename(path):
        return [path] if os.path.isfile(path) else []
    folder, name = os.path.split(path)
    pattern = re.compile(re.escape(name).replace('\\#\\#\\#\\#', r'\d{4}') + '$')
    try:
        return sorted(os.path.join(folder, item) for item in os.listdir(folder) if pattern.match(item))
    except OSError:
        return []


def alembic_schemas(path):
    """The geometry schemas an Alembic file holds, read with Maya's own Alembic module."""
    import alembic
    found, pending = set(), [alembic.Abc.IArchive(path).getTop()]
    while pending:
        item = pending.pop()
        for index in range(item.getNumChildren()):
            child = item.getChild(index)
            schema = child.getMetaData().get('schema') or ''
            found.add(schema.rsplit('_v', 1)[0])
            pending.append(child)
    return found


def usd_stage_choice(proxy, path):
    """A prim in an Outliner stage, named by its MayaUSD proxy shape; the graph opens the stage's own file."""
    return 'usdstage:' + json.dumps([proxy, path], separators=(',', ':'))


def usd_stage_address(choice):
    address = _choice_address(choice, 'usdstage:', 'USD stage', 2,
                              lambda address: address[0].startswith('|') and address[1].startswith('/'))
    return tuple(address) if address is not None else None


def usd_pick(choice):
    """The USD source an artist picked for an object's USD pair, or None for any other choice: a prim in a saved file,
    or in an Outliner stage, which the graph reads through the stage's own file."""
    address = usd_address(choice)
    if address:
        return {'kind': 'file', 'file': address[0], 'proxy': None, 'prim': address[1]}
    address = usd_stage_address(choice)
    if address:
        return {'kind': 'stage', 'file': None, 'proxy': address[0], 'prim': address[1]}
    return None


def outliner_edits_blocking_selection(sources, scene):
    proxies = dict.fromkeys(address[0] for source in sources if (address := usd_stage_address(source)))
    notes = [scene.usd_stage_note(proxy) for proxy in proxies]
    if any(notes):
        return '\n'.join(filter(None, notes)) + ' Or choose the saved USD file to use its on-disk values.'
    return ''


def usd_type_matches(actual, expected):
    """A prim fits an object when it has the recorded schema type or one derived from it; '' records no type."""
    if not expected or actual == expected:
        return True
    from pxr import Usd
    found, wanted = (Usd.SchemaRegistry.GetTypeFromSchemaTypeName(name) for name in (actual, expected))
    return not found.isUnknown and not wanted.isUnknown and found.IsA(wanted)


def proxy_label(proxy):
    """An Outliner stage's name as the artist sees it: its transform's, or the shape's own at the top."""
    parts = proxy.strip('|').split('|')
    return parts[-2] if len(parts) > 1 else parts[-1]


def root_graph_input(commands, graph, peer, inputs=None):
    """The graph input a Bifrost peer names, such as 'bifrostGraphShape1.file'; None for any node's port."""
    c = commands
    path, separator, name = peer.lstrip('/').partition('.')
    root_type = c.vnnNode(graph, '/', queryTypeName=True)
    aliases = {'', graph, graph.lstrip('|'), graph.rsplit('|', 1)[-1],
               root_type.rsplit(',', 1)[-1] if isinstance(root_type, str) else ''}
    inputs = query_list(c.vnnCompound(graph, '/', listPorts=True, inputPort=True)) if inputs is None else inputs
    return name if separator and path in aliases and name in inputs else None


def read_usd_prim_type(filename, path):
    """Read the example prim from disk, even if Maya holds unsaved edits to the same layer."""
    facts = render_settings_query(filename, prim_path=path)
    if facts.get('error'):
        raise ValueError('Cannot inspect the saved USD example: ' + facts['error'])
    if 'prim_type' not in facts:
        raise ValueError('{} is not in {}.'.format(path, os.path.basename(filename)))
    return facts['prim_type']


STOCK_TOPOLOGY_NOTE = ('This mesh changes topology over time. The stock USD reader keeps its first topology, '
                       'so later frames may be wrong.')


def stock_usd_classifier(facts, only=None):
    """A stock_usd_selection for one saved inventory, indexed once so a whole picker list costs one pass. `only` limits
    the index to the meshes at or under one prim, so a single check costs no more than that prim's subtree."""
    known = {item['path'] for item in facts['prims']}
    within = None if only is None else only.rstrip('/') + '/'
    summaries = None

    def subtree_summaries():
        # For each prim with a mesh at or under it: whether any such mesh moves or changes topology. A mesh moves
        # when its points change or when it or any ancestor has a time-varying transform.
        meshes, moving, result = facts['meshes'], set(facts['moving']), {}
        for mesh, fields in meshes.items():
            if within is not None and mesh != only and not mesh.startswith(within):
                continue
            ancestors, path = [], mesh
            while path and path != '/':
                ancestors.append(path)
                path = path.rpartition('/')[0]
            ancestors.append('/')
            animated = fields['points_change'] or any(item in moving for item in ancestors)
            for item in ancestors:
                flags = result.setdefault(item, [False, False])
                flags[0] |= animated
                flags[1] |= fields['topology_changes']
        return result

    def select(path, port_type):
        """Refuse what would deliver nothing or a fragment; report what the reader cannot follow."""
        nonlocal summaries
        if path not in known:
            raise ValueError('That prim is not in this USD file: ' + path)
        meshes = facts['meshes']
        if path in meshes and meshes[path]['children']:
            # The stock reader returns no meshes when the selected Mesh prim has children (observed on Bifrost 3.2.0.8).
            raise ValueError('The USD reader returns nothing for a Mesh with child prims. Choose its parent instead: ' + path)
        if summaries is None:
            summaries = subtree_summaries()
        if path not in summaries:
            raise ValueError('There is no mesh at or under ' + path)
        if port_type == 'Object' and path not in meshes:
            raise ValueError('This input takes one mesh. Choose a Mesh prim, not a group: ' + path)
        animated, topology_changes = summaries[path]
        return {'animated': animated, 'topology_changes': topology_changes}

    return select


def stock_usd_selection(facts, path, port_type):
    """Refuse what would deliver nothing or a fragment; report what the reader cannot follow."""
    return stock_usd_classifier(facts, only=path)(path, port_type)


def stock_usd_route(commands, graph, compound, port, *, allow_shared_element=False, inspect_empty=False):
    """Follow one input back through the stock reader; None for any other producer."""
    peers = query_list(commands.vnnNode(graph, compound, listConnectedNodes=True, connectedTo=port))
    if len(peers) == 1:
        return stock_usd_output_route(commands, graph, '/' + peers[0].lstrip('/'), allow_shared_element, inspect_empty)


def stock_usd_output_route(commands, graph, source, element_only, inspect_empty=False):
    """Trace a stock reader output. A list element can share a verified first-mesh output read-only."""
    c = commands

    peers = partial(root_peers, c, graph)

    def literal(node, name):
        value = c.vnnNode(graph, node, queryPortDefaultValues=name)
        return value if isinstance(value, str) and not peers(node, name) else None

    node, _, output = source.rpartition('.')
    element = None
    if c.vnnNode(graph, node, queryTypeName=True) == STOCK_USD_NODES['element'] and output == 'value':
        element, feed = node, peers(node, 'array')
        if (len(feed) != 1 or peers(node, 'index') or not element_only and len(peers(node, 'value')) != 1
                or element_only and literal(node, 'index') != '0'):
            return None
        node, _, output = feed[0].rpartition('.')
    if c.vnnNode(graph, node, queryTypeName=True) != STOCK_USD_NODES['reader'] or output != 'mesh':
        return None
    supply = peers(node, 'stage')
    if len(supply) != 1:
        return None
    stage, _, output = supply[0].rpartition('.')
    if output != 'stage' or not stage or c.vnnNode(graph, stage, queryTypeName=True) != STOCK_USD_NODES['stage']:
        return None
    filename, prim = literal(stage, 'file'), literal(node, 'prim_path')
    frame = peers(node, 'frame')
    if filename is None or prim is None or len(frame) > 1 or (not inspect_empty and not (filename and prim)):
        return None
    if element_only and (element is None or frame and (
            frame[0].rpartition('.')[2] != 'frame'
            or c.vnnNode(graph, frame[0].rpartition('.')[0], queryTypeName=True) != STOCK_USD_NODES['time'])):
        return None
    return {'stage': stage, 'reader': node, 'element': element, 'file': filename, 'prim': prim,
            'time': frame[0].rpartition('.')[0] if frame else None,
            'shared': len(peers(node, 'mesh')) != 1 or len(peers(stage, 'stage')) != 1}


def reader_output_uses(commands, graph, node):
    ports = query_list(commands.vnnNode(graph, node, listPorts=True, outputPort=True))
    return [(port, peer) for port in ports for peer in root_peers(commands, graph, node, port)]


def file_reader_route(commands, graph, compound, port):
    """Follow one input back through a stock file reader, and get_from_array for an Object input; None for any other
    producer. The file is the reader's literal, '' when something else sets it."""
    c = commands

    peers = partial(root_peers, c, graph)

    feed = peers(compound, port)
    if len(feed) != 1:
        return None
    node, _, output = feed[0].rpartition('.')
    element = None
    if c.vnnNode(graph, node, queryTypeName=True) == STOCK_USD_NODES['element'] and output == 'value':
        element, feed = node, peers(node, 'array')
        if len(feed) != 1 or peers(node, 'index') or len(peers(node, 'value')) != 1:
            return None
        node, _, output = feed[0].rpartition('.')
    definition = c.vnnNode(graph, node, queryTypeName=True)
    kind = next((key for key, spec in FILE_READERS.items() if spec['definition'] == definition), None)
    if kind is None or output not in FILE_READERS[kind]['outputs']:
        return None
    literal = lambda name: (c.vnnNode(graph, node, queryPortDefaultValues=name) if not peers(node, name) else None)
    filename, directory = literal('filename'), literal('directory')
    frame, cast = peers(node, 'frame'), None
    if len(frame) == 1 and c.vnnNode(graph, frame[0].rpartition('.')[0], queryTypeName=True) == FILE_READER_CAST:
        cast = frame[0].rpartition('.')[0]
        frame = peers(cast, 'from')
    clock = frame[0].rpartition('.')[0] if len(frame) == 1 else None
    if clock is not None and (c.vnnNode(graph, clock, queryTypeName=True) != STOCK_USD_NODES['time']
                              or frame[0].rpartition('.')[2] != 'frame'):
        clock = None
    rate = literal('frame_rate') if kind == 'alembic' else None
    return {'kind': kind, 'reader': node, 'output': output, 'element': element, 'cast': cast, 'time': clock,
            'file': filename if isinstance(filename, str) and not directory else '',
            'frame_rate': rate if isinstance(rate, str) else None,
            'shared': len(reader_output_uses(c, graph, node)) != 1}


def geometry_attribute(role):
    return GEOMETRY_ATTRIBUTES[role['node_types'][0]] if len(role['node_types']) == 1 else EITHER_ATTRIBUTE


def native_family(plug):
    """The source family a native plug belongs to, from its attribute."""
    return next(family for family, attribute in GEOMETRY_ATTRIBUTES.items() if plug.endswith('.' + attribute))


def input_use_label(row):
    """How an observed input reads in the Source column."""
    if row.get('source_label'):
        return row['source_label']
    chain = row['chain']
    if chain is None:
        return row['input']['type']
    source = chain['source']
    if source.get('provider') == 'usd_attribute':
        return 'USD attribute ' + source['property']
    if source.get('provider') == 'file':
        return '{} file, {}'.format(FILE_READERS[source['reader']]['label'], source['attribute'])
    if source.get('provider') == 'native':
        families = tuple(source['node_types'])
        if chain['port_type'] == OBJECT_ARRAY:
            return {('mesh',): 'Meshes, in order', ('nurbsCurve',): 'Curves, in order'}[families]
        if source.get('merge'):
            return 'Curves, merged'
        return {('mesh',): 'Mesh', ('nurbsCurve',): 'Curve', tuple(EITHER_GEOMETRY): 'Mesh or curve'}[families]
    if 'object' in source:
        return scene_label(source['object']) + '.' + source['attribute']
    refs = [ref for part in row['input'].get('contributions', ()) for ref in part['sources'] or ()]
    return refs[0]['endpoint'].lstrip('/') if refs else source['attribute']


def typed_port(data_type):
    """A concrete type the connector can wire but whose payload it cannot read; its row reads 'payload not verified'."""
    return (isinstance(data_type, str) and data_type not in VALUE_TYPES and data_type != 'auto'
            and not array_element_type(data_type)
            and bool(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9:]*(?:<[A-Za-z_0-9:<>, ]+>)?', data_type)))


def typed_source(role):
    """Only a Bifrost output can supply a type the connector cannot read."""
    return role.get('kind') == 'value_source' and (role.get('provider') == 'bifrost' or (
        bool(role.get('node_types')) and set(role['node_types']) <= set(GRAPH_TYPES)))


def output_choice(graph, node, port):
    return 'bifrost:' + json.dumps([graph, node, port], separators=(',', ':'))


def output_address(choice):
    address = _choice_address(choice, 'bifrost:', 'Bifrost output', 3, lambda address: (
        address[0].startswith('|') and re.fullmatch(r'/[A-Za-z_][A-Za-z_0-9]*', address[1])
        and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', address[2])))
    return tuple(address) if address is not None else None


def matrix_collection(role):
    return role.get('kind') == 'matrix_collection'


def preset_filename(name):
    """One portable display name also names its JSON file."""
    if (not isinstance(name, str) or not name or name != name.strip()
            or name.startswith('.') or name.endswith('.')
            or re.search(r'[<>:"/\\|?*\x00-\x1f]', name)
            or len(name.encode('utf-8')) > 240
            or re.fullmatch(r'(?i:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])', name.split('.')[0])):
        raise ValueError('Use a nonempty filename-safe preset name, without slashes or trailing dots/spaces.')
    return name + '.json'


# Recorded processing routes (preset format 3) were retired on 2026-11-23; such a preset is refused, never rewritten.
ROUTE_RETIRED = 'Recorded graph-input routes are no longer supported; drop the graph again to recapture this preset.'


def require_editor_preset_format(data):
    """Accept preset format versions 1 and 2 only; the contents may still be an incomplete draft."""
    if not isinstance(data, dict) or type(data.get('format_version')) is not int or data['format_version'] not in (1, 2):
        raise ValueError(ROUTE_RETIRED if isinstance(data, dict) and data.get('format_version') == 3
                         else 'Unsupported preset format; expected format_version 1 or 2.')


def validate_editor_preset(data):
    """Validate a preset the UI loads or saves: the format version first, then the full checks."""
    return validate_preset(data)  # validate_preset checks the format version first.


def target_parts(preset):
    """Each target with a one-target preset of its own inputs, sources and USD pair, so one-target code serves every
    preset. A one-target preset is its own only part."""
    if 'targets' not in preset:
        return [(preset['target'], deepcopy(preset))]
    parts = []
    for entry in preset['targets']:
        mappings = [{key: value for key, value in mapping.items() if key != 'target'}
                    for mapping in preset['mappings'] if mapping.get('target') == entry['id']]
        used = {mapping['source'] for mapping in mappings}
        roles = []
        for role in preset['sources']:
            pair = role.get('usd') if isinstance(role.get('usd'), dict) else None
            own_pair = pair is not None and pair.get('target') == entry['id']
            if role['id'] not in used and not own_pair:
                continue
            role = {key: value for key, value in role.items() if key != 'usd'}
            if own_pair:
                role['usd'] = {key: value for key, value in pair.items() if key != 'target'}
            roles.append(deepcopy(role))
        target = {key: value for key, value in entry.items() if key != 'id'}
        parts.append((entry, {'format_version': preset['format_version'], 'name': preset['name'], 'target': target,
                              'sources': roles, 'mappings': deepcopy(mappings)}))
    return parts


def preset_target_kind(preset):
    """Graph or compound. A preset with several targets holds only compounds and nodes."""
    return preset['target']['kind'] if 'target' in preset else 'compound'


def planned_parts(targets):
    """The instances a plan touches: an assignment row stands for one instance per preset target."""
    return [part for target in targets for part in target.get('parts', [target])]


def plug_key(mapping):
    """Where an object's plug for one input sits in its plug table: under the input's name, and under its target too in
    a preset with several targets, whose inputs of one name may read different attributes of the same object."""
    return (mapping['target'], mapping['port']) if mapping.get('target') else mapping['port']


def target_mappings(preset, target):
    """The mappings one instance fills: in a preset with several targets, those of the target it fills."""
    part = target.get('part')
    return [mapping for mapping in preset['mappings'] if part is None or mapping.get('target') == part]


def combined_role_row(rows, require_agreement=False):
    """One source's state across an assignment row's targets: Connected only when every target is, Disconnected
    only when none is wired. A source the wired targets agree on stays known, so Fix can restore the rest."""
    statuses = [row['status'] for row in rows]
    status = next((kind for kind in ('Mapping changed', 'Unavailable') if kind in statuses), None) or (
        'Connected' if all(kind == 'Connected' for kind in statuses) else
        'Disconnected' if all(kind == 'Disconnected' for kind in statuses) else 'Partial')
    known = []
    for row in rows:
        if row['source'] is not None and row['source'] not in known:
            known.append(row['source'])
    result = {'status': status, 'objects': list(dict.fromkeys(path for row in rows for path in row['objects'])),
              'source': known[0] if len(known) == 1 else None}
    if require_agreement and len(known) > 1:
        result['source_conflict'] = True
        if status == 'Connected':
            result['status'] = 'Partial'
    if any(row.get('selection_observed') for row in rows):
        result['selection_observed'] = True
    if all(row.get('stage_default') for row in rows):
        result['stage_default'] = True
    if status == 'Connected' and any(row.get('tier') == 'typed' for row in rows):
        result['tier'] = 'typed'
    for key in ('error', 'note', 'stage_note'):
        text = next((row[key] for row in rows if row.get(key)), '')
        if text:
            result[key] = text
    return result


def assignment_targets(preset, found):
    """One graph's assignments for a preset with several targets: each way of filling every target with a different
    instance, in the preset's target order. found holds each target's matching instances in the graph, in target
    order; a graph missing a target offers nothing. Make Connections lists one row per graph and picks among these."""
    if not found or not all(found):
        return []
    def distinct_parts(parts, used):
        if len(parts) == len(found):
            yield parts
            return
        for part in found[len(parts)]:
            compound = part['key'][1]
            if compound not in used:
                yield from distinct_parts(parts + (part,), used | {compound})

    def maya_feeds(part, role_id):
        # A shared exposure is one physical Maya plug, even if two target instances consume it.
        feeds = set()
        for mapping in target_mappings(preset, part):
            if mapping['source'] == role_id:
                item = part['inputs'][mapping['port']]
                if (item.get('route') or {}).get('external_pairs'):
                    feeds.add((item['exposure'], mapping.get('node'), mapping.get('attribute')))
        return feeds

    rows = []
    for parts in distinct_parts((), set()):
        compounds = tuple(part['key'][1] for part in parts)
        referenced = all(part['referenced'] for part in parts)
        roles = {}
        for role in preset['sources']:
            role_id = role['id']
            part_rows = [part['roles'][role_id] for part in parts if role_id in part['roles']]
            usd_part = next((part for part in parts if (part.get('usd', {}).get(role_id) or {}).get('prim')), None)
            in_force = usd_part['roles'][role_id] if usd_part else None
            if in_force and not referenced:
                for part in parts:
                    row = part['roles'].get(role_id)
                    if not row or row is in_force or row['status'] == 'Disconnected' or row['source'] == in_force['source']:
                        continue
                    feeds = maya_feeds(part, role_id)
                    if (in_force['status'] == 'Connected' and row['source'] is not None
                            and row['status'] in ('Connected', 'Partial') and feeds and feeds <= maya_feeds(usd_part, role_id)):
                        continue
                    in_force = dict(in_force, status='Partial', source_conflict=True)
                    break
            roles[role_id] = in_force or combined_role_row(part_rows, require_agreement=not referenced)
        row = {'key': (parts[0]['key'][0], compounds), 'graph_uuid': parts[0]['graph_uuid'], 'automatic': False,
               'referenced': referenced, 'parts': deepcopy(list(parts)), 'roles': roles,
               'error': '\n'.join(part['error'] for part in parts if part['error']),
               'writable': all(part['writable'] for part in parts)}
        usd = {role_id: route for part in parts for role_id, route in part.get('usd', {}).items()}
        if usd:
            row['usd'] = deepcopy(usd)
        rows.append(row)
    return rows


def assignment_instances(target):
    return {(target['key'][0], part['key'][1]) for part in target.get('parts', [target])}


def assignment_is_complete(target):
    return not target.get('error') and all(
        not state.get('error') and not state.get('source_conflict') and (
            state['status'] == 'Connected' and state['source'] is not None
            or state['status'] == 'Disconnected' and state.get('stage_default'))
        for state in target['roles'].values())


def split_assignments(targets, confirmed=(), authored=None, *, needs_confirmation=False):
    """Show wired assignments in Connections. When local compatibility allows several assignments, a graph can
    establish the local picks with complete, agreeing wires from shared roles. The artist can also explicitly connect
    one choice for this window. Conflicting or indistinguishable combinations remain selectable in Bifrost Graphs."""
    confirmed = {(target['key'], target.get('graph_lifetime')) for target in confirmed}
    authored_instances = assignment_instances(authored) if authored else set()

    def wired(part):
        return any(row['status'] != 'Disconnected' for row in part['roles'].values())

    def shares_source(local, parts):
        return any(state['status'] == 'Connected' and state['source'] is not None and any(
            peer is not local and peer['roles'].get(role, {}).get('status') == 'Connected'
            and peer['roles'][role]['source'] == state['source'] for peer in parts)
                   for role, state in local['roles'].items())

    inventory, choices = [], {}
    for target in targets:
        parts = target.get('parts', [target])
        instances = assignment_instances(target)
        locals_ = [part for part in target.get('parts', ()) if not part['referenced']]
        # Every slot can be ambiguous in a mixed preset. Independent tuples that share no instances need no tie-break.
        if locals_:
            for part in parts:
                for instance in instances:
                    choices.setdefault((instance, part['part']), set()).add(part['key'][1])
        inventory.append((target, parts, instances, bool(locals_)))

    ranked, claims, ties = [], set(), set()
    for target, parts, instances, mixed in inventory:
        if target is not authored and instances & authored_instances:
            continue
        wired_count = sum(map(wired, parts))
        if not wired_count:
            continue
        states = target['roles'].values()
        agreed = sum(state['status'] != 'Disconnected' and state['source'] is not None for state in states)
        verified = mixed and (target['key'], target.get('graph_lifetime')) in confirmed
        complete = assignment_is_complete(target)
        if target is authored and (not complete or needs_confirmation):
            continue  # The freshly mapped graph still needs an explicit Connect.
        if mixed:
            if any(state.get('source_conflict') for state in states):
                continue
            variable = [part for part in parts
                        if any(len(choices[(instance, part['part'])]) > 1 for instance in instances)]
            if variable and not verified and (not complete or not (
                    target is authored or target.get('dedicated_mesh') or all(shares_source(part, parts) for part in variable))):
                continue
        score = (verified or complete and bool(target is authored or target.get('dedicated_mesh')), agreed, wired_count)
        keys = {(instance, score) for instance in instances} if mixed else set()
        ties.update(claims & keys)
        claims.update(keys)
        ranked.append((score, target, instances, keys))

    connected, taken = set(), set()
    for _, target, instances, keys in sorted(ranked, key=lambda item: item[0], reverse=True):
        if not keys & ties and not instances & taken:
            connected.add(target['key'])
            taken.update(instances)
    active = [target for target in targets if target['key'] in connected]
    available = [target for target, parts, instances, mixed in inventory
                 if not instances & taken and (target is authored or mixed or not any(map(wired, parts)))]
    return active, available


def validate_target_list(data):
    """Each target must make a valid one-target preset with its inputs. A compound with null type_name matches by
    its local input interface. Graph Inputs stays a target on its own."""
    preset_filename(data.get('name'))
    targets, sources, mappings = data.get('targets'), data.get('sources'), data.get('mappings')
    if 'target' in data or not isinstance(targets, list) or len(targets) < 2:
        raise ValueError('A preset with several targets lists two or more compound targets.')
    ids = set()
    for target in targets:
        if (not isinstance(target, dict) or not set(target) <= {'id', 'kind', 'type_name', 'label'}
                or not isinstance(target.get('id'), str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', target['id'])
                or target['id'] in ids):
            raise ValueError('Each target needs a unique id.')
        if target.get('kind') != 'compound':
            raise ValueError('Graph Inputs is a target only on its own.')
        if 'type_name' not in target:
            raise ValueError('Each compound target needs a definition or a null type_name for local matching.')
        ids.add(target['id'])
    if (not isinstance(sources, list) or not isinstance(mappings, list)
            or any(not isinstance(item, dict) for item in sources + mappings)
            or any(not isinstance(role.get('id'), str) for role in sources)
            or any(not isinstance(mapping.get('source'), str) for mapping in mappings)):
        raise ValueError('Capture at least one complete source → graph input → compound input chain.')
    def known_target(value):
        return isinstance(value, str) and value in ids
    if (any(not known_target(mapping.get('target')) for mapping in mappings)
            or any(not isinstance(role['usd'], dict) or not known_target(role['usd'].get('target'))
                   for role in sources if 'usd' in role)):
        raise ValueError('Each input and USD pair names one of the preset’s targets.')
    placed = set()
    for entry, part in target_parts(data):
        try:
            validate_preset(part)
        except ValueError as error:
            type_name = entry['type_name']
            label = entry.get('label') or (type_name.rsplit(',', 1)[-1] if isinstance(type_name, str) else '') or entry['id']
            raise ValueError('{}: {}'.format(label, error))
        placed.update(role['id'] for role in part['sources'])
    if placed != {role['id'] for role in sources} or len(placed) != len(sources):
        raise ValueError('Source roles need unique IDs, and each feeds at least one target.')
    return deepcopy(data)


def mapping_type_problem(role, port_type, attribute, already_mapped, format_version):
    """Whether one mapping's port type or attribute cannot carry its source role. Readers and files feed one input."""
    if stock_usd_role(role):
        return port_type not in ('Object', OBJECT_ARRAY) or attribute != 'mesh' or already_mapped
    if usd_attribute_role(role):
        return attribute != 'value' or already_mapped or port_type != usd_reader_value_type(role['usd_type'])
    if file_role(role):
        return port_type not in ('Object', OBJECT_ARRAY) or attribute != role['output'] or already_mapped
    if geometry_role(role):
        return port_type != geometry_port_type(role) or attribute != geometry_attribute(role)
    if matrix_collection(role):
        return port_type != MATRIX_ARRAY
    if collection_role(role):
        return not array_element_type(port_type)
    return port_type not in VALUE_TYPES and not (format_version == 2 and typed_source(role) and typed_port(port_type))


def validate_preset(data):
    """Validate at the file/capture boundary; return independent ordinary data."""
    require_editor_preset_format(data)
    if 'route' in data:
        raise ValueError(ROUTE_RETIRED)
    if 'targets' in data:
        return validate_target_list(data)
    preset_filename(data.get('name'))
    target = data.get('target')
    if (not isinstance(target, dict) or target.get('kind') not in ('compound', 'graph')
            or (target.get('kind') == 'graph' and (data['format_version'] != 2 or target.get('type_name') is not None))
            or (target.get('type_name') is not None
                and (not isinstance(target['type_name'], str) or not target['type_name'].strip()))
            or ('label' in target and (not isinstance(target['label'], str) or not target['label'].strip()))):
        raise ValueError('A preset needs one compound target, or a format-2 graph-input target without a published type.')
    sources, mappings = data.get('sources'), data.get('mappings')
    # An object read only through its USD pair has no mappings; every other role still needs one.
    usd_only = isinstance(sources, list) and all(isinstance(role, dict) and usd_object_role(role) for role in sources)
    if not isinstance(sources, list) or not sources or not isinstance(mappings, list) or not (mappings or usd_only):
        raise ValueError('Capture at least one complete source → graph input → compound input chain.')
    roles = {}
    for role in sources:
        if not isinstance(role, dict):
            raise ValueError('Invalid source role.')
        identity, nodes = role.get('id'), role.get('nodes')
        if (not isinstance(identity, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', identity)
                or identity in roles or not isinstance(role.get('label'), str) or not role['label'].strip()
                or (value_role(role) and (data['format_version'] != 2 or nodes is not None))
                or (not value_role(role) and not usd_object_role(role) and (role.get('kind') is not None
                    or not isinstance(nodes, dict) or not nodes or not set(nodes) <= {'transform', 'shape'}
                    or any(not isinstance(value, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', value)
                           for value in nodes.values())))):
            raise ValueError('Source roles need unique IDs, labels and transform/shape node types.')
        if 'element_layout' in role and (role.get('kind') != 'geometry_collection' or target['kind'] != 'compound'
                or role['element_layout'] not in ('fanin', 'array')):
            raise ValueError('Ordered geometry needs an Object array on a compound or node.')
        if 'usd' in role:
            usd = role['usd']
            if (target['kind'] != 'compound' or data['format_version'] not in (1, 2)
                    or not (usd_object_role(role) or usd_pair_role(role))
                    or not isinstance(usd, dict) or not {'stage', 'prim', 'prim_type'} <= set(usd)
                    <= {'stage', 'prim', 'prim_type', 'file_only', 'time', 'optional', 'siblings', 'read_only'}
                    or 'read_only' in usd and type(usd['read_only']) is not bool
                    or 'optional' in usd and (usd['optional'] is not True or not usd_object_role(role))
                    or 'siblings' in usd and (not isinstance(usd['siblings'], list) or not usd['siblings']
                        or any(not isinstance(port, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', port)
                               for port in usd['siblings'])
                        or len(set(usd['siblings'])) != len(usd['siblings'])
                        or any(usd[key] in usd['siblings'] for key in ('stage', 'prim')))
                    or any(not isinstance(usd[key], str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', usd[key])
                           for key in ('stage', 'prim'))
                    or usd['stage'] == usd['prim'] or not isinstance(usd['prim_type'], str)
                    or 'file_only' in usd and (usd['file_only'] is not True or usd['prim_type'] != 'Camera')
                    or 'time' in usd and (usd.get('file_only') is not True or not isinstance(usd['time'], str)
                                         or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', usd['time']))):
                raise ValueError('A USD pair needs a Stage input, a prim-path input and a prim type or Any prim on a compound target.')
        if usd_object_role(role):
            if data['format_version'] != 2 or set(role) != {'id', 'label', 'kind', 'usd'}:
                raise ValueError('A USD object needs format 2 and nothing but its USD pair.')
        elif usd_attribute_role(role):
            if (data['format_version'] != 2 or target['kind'] != 'compound' or role.get('provider') != 'usd_attribute'
                    or set(role) != {'id', 'label', 'kind', 'provider', 'property', 'usd_type'}
                    or not isinstance(role['property'], str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?::[A-Za-z_][A-Za-z_0-9]*)*', role['property'])
                    or not isinstance(role['usd_type'], str) or not usd_reader_value_type(role['usd_type'])):
                raise ValueError('A traced USD reader needs its named property and supported USD value type.')
        elif render_settings_role(role):
            if (data['format_version'] != 2 or role.get('provider') != 'render_settings'
                    or set(role) != {'id', 'label', 'kind', 'provider'}):
                raise ValueError('Render settings need format 2 and the render_settings provider.')
        elif stock_usd_role(role):
            if (data['format_version'] != 2 or target['kind'] != 'compound' or role.get('provider') != 'usd'
                    or set(role) != {'id', 'label', 'kind', 'provider'}):
                raise ValueError('A USD mesh source needs format 2, a compound target and no other fields.')
        elif file_role(role):
            if (data['format_version'] != 2 or target['kind'] != 'compound' or role.get('provider') != 'file'
                    or set(role) != {'id', 'label', 'kind', 'provider', 'reader', 'output'}
                    or not isinstance(role['reader'], str) or role['reader'] not in FILE_READERS
                    or role['output'] not in FILE_READERS[role['reader']]['outputs']):
                raise ValueError('A file reader input needs format 2, a compound target, a reader kind and one of its outputs.')
        elif geometry_role(role):
            if (data['format_version'] != 2 or role.get('provider') != 'native'
                    or role.get('node_types') not in [[family] for family in GEOMETRY_ATTRIBUTES] + (
                        [EITHER_GEOMETRY] if role['kind'] == 'geometry_source' else [])
                    or 'contribution' in role or 'output_type_name' in role):
                raise ValueError('Native geometry roles need format 2 and one mesh or nurbsCurve source family.')
            if role['kind'] == 'geometry_merge' and role['node_types'] != ['nurbsCurve']:
                raise ValueError('Only curves merge into one Object; several meshes make an array.')
            settings = role.get('settings', {})
            if (not isinstance(settings, dict) or any(
                    not isinstance(key, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', key) or key in NATIVE_FIXED_FIELDS
                    or not isinstance(value, str) or re.search(r'[;={}]', value) for key, value in settings.items())):
                raise ValueError('Native geometry settings need plain field names and values.')
            problem = next(filter(None, (native_setting_problem(role['node_types'], key, value)
                                         for key, value in settings.items())), None)
            if problem:
                raise ValueError(problem)
        elif value_role(role):
            node_types = role.get('node_types', [])
            if (role.get('provider', 'maya') not in ('maya', 'bifrost')
                    or not isinstance(node_types, list)
                    or any(not isinstance(item, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', item)
                           for item in node_types)
                    or len(set(node_types)) != len(node_types)
                    or (role.get('provider', 'maya') == 'maya' and not node_types
                        and (not matrix_collection(role) or 'provider' in role or 'node_types' in role))
                    or role.get('contribution', 'scalar') not in ('scalar', 'array')
                    or (role.get('contribution') == 'array' and not collection_role(role))
                    or (role.get('provider') == 'bifrost' and node_types)
                    or (role.get('output_type_name') is not None and
                        (not isinstance(role['output_type_name'], str) or not role['output_type_name'].strip()))):
                raise ValueError('Invalid value-source requirements.')
        roles[identity] = role
    if target['kind'] == 'graph' and any(role.get('provider') == 'bifrost' for role in sources):
        raise ValueError('Graph inputs require external sources; select an already exposed other-graph output.')
    ports, used, slot_indices, slot_parents = set(), set(), set(), set()
    for mapping in mappings:
        if not isinstance(mapping, dict):
            raise ValueError('Invalid mapping row.')
        if 'target' in mapping:
            raise ValueError('Only a preset with several targets names a target on each input.')
        port, graph_port = mapping.get('port'), mapping.get('graph_port')
        if (not isinstance(port, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)?', port)
                or not isinstance(graph_port, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', graph_port)):
            raise ValueError('Mappings require ordinary named graph and compound input ports.')
        parent, separator, _ = port.partition('.')
        if separator:
            index = mapping.get('slot_index')
            if type(index) is not int or index < 0:
                raise ValueError('A named mesh slot needs its nonnegative child index.')
            if (parent, index) in slot_indices:
                raise ValueError('A named mesh slot index can be mapped only once on its parent input.')
            slot_indices.add((parent, index))
            slot_parents.add(parent)
        elif 'slot_index' in mapping:
            raise ValueError('Only a named mesh slot can record a child index.')
        source, part, attribute = mapping.get('source'), mapping.get('node'), mapping.get('attribute')
        if (not isinstance(source, str) or source not in roles or usd_object_role(roles[source])
                or not isinstance(part, str) or (part != 'object' if value_role(roles[source])
                                               else part not in roles[source]['nodes'])
                or not isinstance(attribute, str) or not re.fullmatch(
                    r'[A-Za-z_][A-Za-z_0-9]*(?:\[\d+\])?(?:\.[A-Za-z_][A-Za-z_0-9]*)*', attribute)
                or not isinstance(mapping.get('port_type'), str)
                or mapping_type_problem(roles[source], mapping['port_type'], attribute, source in used,
                                        data['format_version'])):
            raise ValueError('Each mapping needs a declared source part, canonical value attribute and supported port type.')
        if separator and (target['kind'] != 'compound' or data['format_version'] != 2
                          or roles[source].get('kind') != 'geometry_source'
                          or roles[source].get('node_types') != ['mesh']):
            raise ValueError('A named slot must map one native mesh to a compound input.')
        if port in ports:
            raise ValueError('A compound input can have only one mapping.')
        if target['kind'] == 'graph' and mapping['graph_port'] != mapping['port']:
            raise ValueError('A graph-input mapping must name its exact boundary port.')
        ports.add(mapping['port'])
        used.add(source)
        if render_settings_role(roles[source]) and (attribute not in RENDER_FIELDS or
                mapping['port_type'] not in (('float', 'double') if attribute == 'deviceAspectRatio' else ('int', 'long'))):
            raise ValueError('Render settings map width and height integers and deviceAspectRatio floating values only.')
    if ports & slot_parents:
        raise ValueError('Choose either a whole compound input or its named mesh slots.')
    if used != {identity for identity, role in roles.items() if not usd_object_role(role)}:
        raise ValueError('Every source role must have at least one mapping.')
    pairs = [role['usd'] for role in sources if 'usd' in role]
    stages = {pair['stage'] for pair in pairs}
    prim_and_time = [pair[key] for pair in pairs for key in ('prim', 'time') if key in pair]
    if (len(set(prim_and_time)) != len(prim_and_time) or stages.intersection(prim_and_time)
            or (ports | slot_parents).intersection(stages | set(prim_and_time))):
        raise ValueError('USD paths and time inputs must be distinct. A Stage can serve several paths.')
    stage_modes = {}
    for pair in pairs:
        read_only = pair.get('read_only', True)
        if stage_modes.setdefault(pair['stage'], read_only) != read_only:
            raise ValueError('Prim paths sharing a Stage input must use the same read-only setting.')
        other_ports = stages | set(prim_and_time) | ports | slot_parents
        if other_ports.intersection(pair.get('siblings', ())):
            raise ValueError('An omitted USD prim path must be distinct from all mapped inputs.')
    return deepcopy(data)


SCHEMA_VERSION = 1
# Each file is written with the lowest schema that represents its features, so older connectors still read the
# presets they support: 1 for one target, 2 for several targets, 3 for saved-file camera sampling, 4 for named
# mesh slots, 5 for ordered geometry and 6 for an explicit USD opener mode.
MULTI_TARGET_SCHEMA = 2
USD_FILE_SCHEMA = 3  # Explicit saved-file camera capability and optional USD sample input.
NAMED_MESH_SLOT_SCHEMA = 4
ORDERED_GEOMETRY_SCHEMA = 5
USD_OPEN_MODE_SCHEMA = 6
GENERIC_PROVIDERS = ('maya', 'native', 'bifrost', 'usd', 'usd_object', 'file', 'render_settings', 'usd_attribute')


def preset_document(preset):
    """The one file form: each source names its provider, and each input names its source."""
    data = deepcopy(preset)
    several = 'targets' in data
    extended = any(role.get('usd', {}).get('file_only') for role in data['sources'])
    slots = any('slot_index' in mapping for mapping in data['mappings'])
    elements = any(role.get('element_layout') for role in data['sources'])
    opener_mode = any('read_only' in role.get('usd', {}) for role in data['sources'])
    document = {'schema': USD_OPEN_MODE_SCHEMA if opener_mode else ORDERED_GEOMETRY_SCHEMA if elements else NAMED_MESH_SLOT_SCHEMA if slots else USD_FILE_SCHEMA if extended
                else MULTI_TARGET_SCHEMA if several else SCHEMA_VERSION,
                'name': data['name']}
    document.update({'targets' if several else 'target': data['targets' if several else 'target']})
    document.update(inputs=data['mappings'], sources=[{
        'id': role['id'], 'label': role['label'], 'cardinality': 'many' if collection_role(role) else 'one',
        'provider': 'usd_object' if usd_object_role(role) else role.get('provider', 'maya'),
        'payload': {key: value for key, value in role.items() if key not in ('id', 'label', 'provider', 'kind')}}
        for role in data['sources']])
    return document


def _document_role(source, port_types):
    role, many = {'id': source['id'], 'label': source['label']}, source['cardinality'] == 'many'
    provider, payload = source['provider'], source['payload']
    if provider == 'native':
        # Cardinality and the input's type together tell an array of objects from curves merged into one.
        merged = many and port_types and all(kind == 'Object' for kind in port_types)
        role.update(kind='geometry_merge' if merged else 'geometry_collection' if many else 'geometry_source', provider=provider)
    elif provider == 'usd':
        role.update(kind='usd_mesh_source', provider=provider)
    elif provider == 'file':
        role.update(kind='geometry_file', provider=provider)
    elif provider == 'usd_attribute':
        if many or set(payload) != {'property', 'usd_type'}:
            raise ValueError('A traced USD reader takes one prim and a fixed property.')
        role.update(kind=provider, provider=provider)
    elif provider == 'usd_object':
        role['kind'] = 'usd_object'
    elif provider == 'render_settings':
        if many or payload:
            raise ValueError('Render settings require one source without extra payload fields.')
        role.update(kind='render_settings', provider=provider)
    elif 'nodes' not in payload:
        matrices = many and port_types and all(kind == MATRIX_ARRAY for kind in port_types)
        role['kind'] = 'matrix_collection' if matrices else 'value_collection' if many else 'value_source'
        if provider != 'maya' or 'node_types' in payload:
            role['provider'] = provider
    role.update(payload)
    return role


def preset_from_document(document):
    """Read one schema file into the engine's working form. A file it cannot honor stays untouched."""
    if (not isinstance(document, dict) or type(document.get('schema')) is not int
            or document['schema'] not in (SCHEMA_VERSION, MULTI_TARGET_SCHEMA, USD_FILE_SCHEMA, NAMED_MESH_SLOT_SCHEMA, ORDERED_GEOMETRY_SCHEMA, USD_OPEN_MODE_SCHEMA)):
        raise ValueError('This preset needs a newer connector; its file is unchanged.')
    schema = document['schema']
    several = schema == MULTI_TARGET_SCHEMA or schema >= USD_FILE_SCHEMA and 'targets' in document
    fields = {'schema', 'name', 'targets' if several else 'target', 'sources', 'inputs'}
    sources, inputs = document.get('sources'), document.get('inputs')
    if 'route' in document:
        raise ValueError(ROUTE_RETIRED + ' Its file is unchanged.')
    # 'omissions' appears only in files of earlier formats, which the unknown-provider check below refuses.
    if (not fields <= set(document) <= fields | (set() if several else {'omissions'})
            or several and (not isinstance(document['targets'], list)
                            or any(not isinstance(target, dict) for target in document['targets']))
            or not several and not isinstance(document['target'], dict)
            or not isinstance(sources, list) or not sources
            or not isinstance(inputs, list) or any(not isinstance(item, dict) or not isinstance(item.get('source'), str)
                                                   for item in inputs)
            or any(not isinstance(source, dict) or set(source) != {'id', 'label', 'provider', 'cardinality', 'payload'}
                   or not isinstance(source['id'], str) or source['cardinality'] not in ('one', 'many')
                   or not isinstance(source['payload'], dict) or {'id', 'label', 'kind', 'provider'}.intersection(source['payload'])
                   or source['provider'] == 'usd_object' and source['cardinality'] != 'one'
                   for source in sources)):
        raise ValueError('This preset file is incomplete; its file is unchanged.')
    slots = any('slot_index' in item or isinstance(item.get('port'), str) and '.' in item['port'] for item in inputs)
    elements = any('element_layout' in source['payload'] for source in sources)
    opener_mode = any(isinstance(source['payload'].get('usd'), dict) and 'read_only' in source['payload']['usd']
                      for source in sources)
    if opener_mode != (schema == USD_OPEN_MODE_SCHEMA):
        raise ValueError('An explicit USD stage read-only setting requires a schema-6 preset.')
    if elements and schema < ORDERED_GEOMETRY_SCHEMA or not elements and schema == ORDERED_GEOMETRY_SCHEMA:
        raise ValueError('Ordered geometry requires a schema-5 preset.')
    if slots and schema < NAMED_MESH_SLOT_SCHEMA or not slots and schema == NAMED_MESH_SLOT_SCHEMA:
        raise ValueError('Named mesh slots require a schema-4 preset; its file is unchanged.')
    if schema < USD_FILE_SCHEMA and any(
            isinstance(source['payload'].get('usd'), dict) and set(source['payload']['usd']) & {'file_only', 'time'}
            for source in sources):
        raise ValueError('USD file sampling requires schema 3; the preset file is unchanged.')
    # Providers from earlier connector versions are refused here too.
    if any(source['provider'] not in GENERIC_PROVIDERS for source in sources):
        raise ValueError('This preset names a source this connector does not know; its file is unchanged.')
    data = deepcopy(document)
    inputs, name = data['inputs'], data['name']
    types_by_source = {}
    for item in inputs:
        types_by_source.setdefault(item['source'], []).append(item.get('port_type'))
    roles = [_document_role(source, types_by_source.get(source['id'], [])) for source in data['sources']]
    targets = data['targets'] if several else [data['target']]
    result = {'name': name, 'sources': roles, 'mappings': inputs}
    result.update({'targets': targets} if several else {'target': data['target']})
    plain = all(target.get('kind') == 'compound' for target in targets) and all('nodes' in role for role in roles)
    return dict(result, format_version=1 if plain else 2)


def preset_from_file(data):
    """Read a preset file, including the older form without a schema field; loading never rewrites a file."""
    if isinstance(data, dict):
        if 'schema' in data:
            return preset_from_document(data)
        mappings = data.get('mappings')
        if isinstance(mappings, list) and any(isinstance(item, dict) and (
                'slot_index' in item or isinstance(item.get('port'), str) and '.' in item['port']) for item in mappings):
            raise ValueError('Named mesh slots require schema 4; the preset file is unchanged.')
    return data


def maya_preset_directory():
    parent = Path(cmds.internalVar(userPresetsDir=True))
    if sys.platform == 'win32':
        # Windows can redirect Documents to a share. Trust the configured Documents
        # location only; PresetStore still checks every component below it.
        import winreg
        try:
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                                r'Software\Microsoft\Windows\CurrentVersion\Explorer\User Shell Folders') as key:
                personal = winreg.QueryValueEx(key, 'Personal')[0]
            documents = Path(os.path.expandvars(personal))
            if documents.is_absolute() and parent.is_relative_to(documents):
                parent = documents.resolve(strict=True) / parent.relative_to(documents)
        except OSError:
            pass  # Use Maya's original path and the normal store checks.
    return parent / PRESET_FOLDER


class PresetStore:
    """Fixed-folder JSON files; no directory is created by read-only loading."""

    def __init__(self, directory, *, validator=validate_preset):
        self.directory = Path(directory).absolute()
        self.validator = validator

    def _folder(self, create=False):
        if any(path.is_symlink() for path in (self.directory,) + tuple(self.directory.parents)):
            raise ValueError('The preset folder must not use a symbolic-link route.')
        if create:
            self.directory.mkdir(parents=True, exist_ok=True)
        return self.directory

    def _path(self, name):
        path = self._folder() / preset_filename(name)
        if path.is_symlink():
            raise ValueError('Preset symbolic links are not supported: ' + path.name)
        return path

    def _files(self):
        folder = self._folder()
        return sorted((path for path in folder.iterdir() if path.suffix.lower() == '.json'),
                      key=lambda path: path.name.casefold()) if folder.exists() else []

    def read(self, name):
        path = self._path(name)
        try:
            data = self.validator(preset_from_file(json.loads(path.read_text(encoding='utf-8'))))
        except RecursionError as error:
            raise ValueError('Preset nesting exceeds the supported depth.') from error
        if data['name'] != name:
            raise ValueError('Preset name must match its filename: ' + path.name)
        return data

    def load(self):
        presets, errors = {}, []
        try:
            files = self._files()
        except (OSError, ValueError) as error:
            return presets, [str(error)]
        counts = {}
        for path in files:
            counts[path.name.casefold()] = counts.get(path.name.casefold(), 0) + 1
        for path in files:
            try:
                if counts[path.name.casefold()] != 1:
                    raise ValueError('Case-insensitive filename collision.')
                if path.suffix != '.json':
                    raise ValueError('Use the .json filename extension.')
                presets[path.stem] = self.read(path.stem)
            except (OSError, ValueError) as error:
                errors.append('{}: {}'.format(path.name, error))
        return presets, errors

    def _available(self, name, except_name=None):
        wanted = preset_filename(name).casefold()
        excluded = preset_filename(except_name) if except_name is not None else None
        for path in self._files():
            if path.name.casefold() == wanted and path.name != excluded:
                raise ValueError('A preset file with that name already exists. Choose another name.')

    def _unchanged(self, expected):
        if preset_document(self.read(expected['name'])) != preset_document(expected):
            raise ValueError('The preset file changed outside this window. Reopen the preset before editing it.')

    def _write(self, data, replace=False):
        path = self._path(data['name'])
        self._folder(create=True)
        descriptor, temporary = tempfile.mkstemp(prefix='.connector-', suffix='.tmp', dir=str(self.directory))
        try:
            with os.fdopen(descriptor, 'w', encoding='utf-8') as stream:
                json.dump(preset_document(data), stream, indent=2, ensure_ascii=False)
                stream.write('\n')
            if replace:
                os.replace(temporary, str(path))
            elif sys.platform == 'win32':
                # Windows rename refuses an existing destination and also works on shares without hard links.
                os.rename(temporary, str(path))
            else:
                # Publish a complete new file without ever overwriting a collision.
                os.link(temporary, str(path))
        finally:
            if os.path.exists(temporary):
                os.unlink(temporary)
        return path

    def save(self, data, expected=None):
        data = self.validator(data)
        if expected is None:
            self._available(data['name'])
        else:
            if data['name'] != expected['name']:
                raise ValueError('Use Rename to change a saved preset name.')
            self._available(data['name'], except_name=expected['name'])
            self._unchanged(expected)
        return self._write(data, replace=expected is not None)

    def rename(self, expected, name):
        self._available(name, except_name=expected['name'])
        self._unchanged(expected)
        if name == expected['name']:
            return deepcopy(expected)
        data = deepcopy(expected)
        data['name'] = name
        data = self.validator(data)
        old, new = self._path(expected['name']), self._path(name)
        same_file = new.exists() and old.samefile(new)
        if same_file:
            # Replacing an alias on a case-insensitive volume retains its old spelling.
            old.rename(new)
            try:
                self._write(data, replace=True)
            except (OSError, ValueError):
                new.rename(old)
                raise
        else:
            self._write(data)
            try:
                self._unchanged(expected)
                old.unlink()
            except (OSError, ValueError):
                new.unlink()
                raise
        return data

    def delete(self, expected):
        self._unchanged(expected)
        self._path(expected['name']).unlink()


def empty_preset(name=''):
    return {'format_version': 1, 'name': name, 'target': {'kind': 'compound', 'type_name': None},
            'sources': [], 'mappings': []}


def load_editor_presets(store):
    """Load and validate every preset in the store; files that fail are reported, not loaded."""
    loaded, errors = store.load()
    presets, errors = {}, list(errors)
    for name, data in loaded.items():
        try:
            preset = validate_editor_preset(data)
            if preset['name'] != name:
                raise ValueError('Preset name must match its store key.')
            presets[name] = preset
        except ValueError as error:
            errors.append('{}: {}'.format(name, error))
    return presets, errors


SHIPPED_PRESET = 'Mesh Contour Generator'  # The preset the installer ships, opened first when present.


def preferred_preset(presets):
    return SHIPPED_PRESET if SHIPPED_PRESET in presets else next(iter(sorted(presets)), None)


class PresetEditor:
    """Saved data and one independent draft; Qt only decides when to discard it."""

    def __init__(self, store):
        self.store = store
        self.presets, self.errors = load_editor_presets(store)
        self.selected = self.previous = None
        self.saved = None
        self.draft = empty_preset()
        self.select(preferred_preset(self.presets))

    @property
    def dirty(self):
        return self.draft != (self.saved if self.saved is not None else empty_preset())

    @property
    def valid(self):
        try:
            validate_editor_preset(self.draft)
            return True
        except ValueError:
            return False

    def select(self, name):
        saved = validate_editor_preset(self.store.read(name)) if name is not None else None
        if saved is not None and saved['name'] != name:
            raise ValueError('Preset name must match its store key.')
        if saved is not None:
            self.presets[name] = saved
        self.selected, self.saved = name, saved
        self.draft = deepcopy(saved) if saved is not None else empty_preset()

    def new(self):
        self.previous = self.selected
        self.select(None)

    def capture(self, data):
        require_editor_preset_format(data)
        self.draft = dict(deepcopy(data), name=self.draft['name'])

    def save(self):
        validate_editor_preset(self.draft)
        path = self.store.save(self.draft, self.saved)
        self.selected = self.draft['name']
        self.saved = deepcopy(self.draft)
        self.presets[self.selected] = deepcopy(self.saved)
        return path

    def rename(self, name):
        updated = self.store.rename(self.saved, name)
        del self.presets[self.selected]
        self.selected = name
        self.saved = updated
        self.presets[name] = deepcopy(updated)
        self.draft['name'] = name  # Captured-but-unsaved mappings survive Rename.

    def save_as(self, name):
        data = validate_editor_preset(dict(self.draft, name=name))
        self.store.save(data)
        self.presets[name] = data
        self.select(name)

    def delete(self):
        self.store.delete(self.saved)
        self.presets, self.errors = load_editor_presets(self.store)
        self.select(preferred_preset(self.presets))


# =====================================================================================================================
# Capture: Define Mapping reads a wired example graph into drafts, one per node it could target, and builds a
# preset from the checked ones. It only reads the scene.
# =====================================================================================================================

def readable_name(value):
    return re.sub(r'(?<=[a-z0-9])(?=[A-Z])', ' ', value).replace('_', ' ').strip().title()


def plural_object_label(label):
    base, suffix = re.fullmatch(r'(.*?)( \(\d+\))?', label, re.DOTALL).groups()
    word = base.lower().rsplit(' ', 1)[-1]
    if word == 'matrix':
        base = base[:-1] + 'ces'
    elif word not in ('settings', 'matrices', 'geometry'):
        base += 'es' if word.endswith(('s', 'sh', 'ch', 'x', 'z')) else 's'
    return base + (suffix or '')


def object_role_labels(roles):
    kinds = []
    for role in roles:
        if 'nodes' in role:
            kinds.append(readable_name(role['nodes'].get('shape') or role['nodes']['transform']))
            continue
        label = role['label']
        if (usd_object_type(role) == 'RenderSettings'
                and re.fullmatch(r'Render Settings(?: Override)?(?: \(\d+\))?', label)):
            label = 'Render Settings Override' if role.get('usd', {}).get('optional') else 'Render Settings'
        kinds.append(label)
    return {role['id']: ('{} ({})'.format(kind, kinds[:index + 1].count(kind))
                         if kinds.count(kind) > 1 else kind)
            for index, (role, kind) in enumerate(zip(roles, kinds))}


def captured_preset(type_name, chains, label=None, target_kind='compound', usd_pairs=()):
    """Group observed parts by DAG object; the compound label is display-only. Each USD pair joins the role holding its
    object's first mapped input, or, with none, becomes a USD object of its own."""
    preset = grouped_preset(type_name, chains, label, target_kind)
    for pair in usd_pairs:
        if pair['port'] is not None:
            owner = next(mapping['source'] for mapping in preset['mappings'] if mapping['port'] == pair['port'])
            next(role for role in preset['sources'] if role['id'] == owner)['usd'] = deepcopy(pair['usd'])
            continue
        preset['format_version'] = 2
        count = sum(usd_object_role(role) for role in preset['sources']) + 1
        preset['sources'].append({'id': 'usd_object_{}'.format(count), 'label': pair['label'], 'kind': 'usd_object',
                                  'usd': deepcopy(pair['usd'])})
    labels = object_role_labels(preset['sources'])
    for role in preset['sources']:
        role['label'] = labels[role['id']]
    # The name is supplied by the editor; validate the rest before accepting a drop.
    validate_preset(dict(preset, name='Captured preset'))
    return preset


def source_group_identity(source):
    """The scene object a captured source groups under, unless the source names its own grouping key."""
    return source.get('grouping_key', source.get('object'))


def grouped_preset(type_name, chains, label=None, target_kind='compound'):
    """The roles and mappings of observed chains, grouped by DAG object, before labels and validation."""
    preset = empty_preset()
    preset['target']['kind'] = target_kind
    if target_kind == 'graph':
        preset['format_version'] = 2
    preset['target']['type_name'] = type_name
    if label:
        preset['target']['label'] = label
    roles, render_roles, render_attributes = {}, {}, {}

    def render_field(chain):
        attribute = chain['source'].get('attribute')
        return attribute in RENDER_FIELDS and chain['port_type'] in (
            ('float', 'double') if attribute == 'deviceAspectRatio' else ('int', 'long'))

    def render_identity(source):
        return source.get('render_binding') or ('maya', source.get('object'))

    def new_role(prefix, chain, **fields):
        """A role of its own for one chain, labelled after its port."""
        preset['format_version'] = 2
        role = dict({'id': '{}_{}'.format(prefix, len(preset['sources']) + 1), 'label': readable_name(chain['port'])},
                    **fields)
        preset['sources'].append(role)
        return role

    def add_mapping(chain, role, attribute, node='object', graph_port=None):
        entry = {'port': chain['port'], 'graph_port': chain['graph_port'] if graph_port is None else graph_port,
                 'port_type': chain['port_type'], 'source': role['id'], 'node': node, 'attribute': attribute}
        preset['mappings'].append(entry)
        return entry

    for chain in chains:
        source = chain['source']
        if ((source.get('render_binding') or source.get('object') == 'defaultResolution'
             and source.get('node_types') == ['resolution']) and render_field(chain)):
            render_attributes.setdefault(render_identity(source), set()).add(source.get('attribute'))
    for chain in chains:
        source = chain['source']
        identity = render_identity(source)
        if set(RENDER_FIELDS) <= render_attributes.get(identity, set()) and render_field(chain):
            preset['format_version'] = 2
            if identity not in render_roles:
                render_roles[identity] = {'id': 'render_settings_{}'.format(len(preset['sources']) + 1),
                                          'label': 'Render Settings', 'kind': 'render_settings',
                                          'provider': 'render_settings'}
                preset['sources'].append(render_roles[identity])
            add_mapping(chain, render_roles[identity], source['attribute'])
            continue
        if source.get('provider') == 'usd_attribute':
            role = new_role('reader', chain, kind='usd_attribute', provider='usd_attribute',
                            property=source['property'], usd_type=source['usd_type'])
            add_mapping(chain, role, 'value', graph_port=chain['port'])
            continue
        if source.get('provider') == 'usd':
            add_mapping(chain, new_role('usd', chain, kind='usd_mesh_source', provider='usd'), 'mesh')
            continue
        if source.get('provider') == 'file':
            role = new_role('file', chain, kind='geometry_file', provider='file', reader=source['reader'],
                            output=source['attribute'])
            add_mapping(chain, role, source['attribute'])
            continue
        if source.get('provider') == 'native':
            role = new_role('geometry', chain, kind='geometry_collection' if chain['port_type'] == OBJECT_ARRAY
                            else 'geometry_merge' if source.get('merge') else 'geometry_source',
                            provider='native', node_types=list(source['node_types']))
            if source.get('element_layout'):
                role['element_layout'] = source['element_layout']
            if source.get('settings'):
                role['settings'] = deepcopy(source['settings'])
            entry = add_mapping(chain, role, source['attribute'])
            if 'slot_index' in chain:
                entry['slot_index'] = chain['slot_index']
            continue
        if (array_element_type(chain['port_type']) or source.get('value_source')
                or source.get('provider') == 'bifrost'):
            role = new_role('collection', chain, kind=('matrix_collection' if chain['port_type'] == MATRIX_ARRAY
                            else 'value_collection') if array_element_type(chain['port_type']) else 'value_source')
            for field in ('provider', 'node_types', 'contribution', 'output_type_name'):
                if field in source:
                    role[field] = deepcopy(source[field])
            add_mapping(chain, role, source['attribute'])
            continue
        identity = source_group_identity(source)
        if identity not in roles:
            roles[identity] = {'id': 'source_{}'.format(len(roles) + 1), 'label': '', 'nodes': {}}
            preset['sources'].append(roles[identity])
        nodes = roles[identity]['nodes']
        for part, node_type in source['nodes'].items():
            if part in nodes and nodes[part] != node_type:
                raise ValueError('The captured DAG object has ambiguous transform/shape relationships.')
            nodes[part] = node_type
        add_mapping(chain, roles[identity], source['attribute'], node=source['part'])
    return preset


OBJECT_TYPES = frozenset(('Object', 'Amino::Object', 'array<Object>', 'array<Amino::Object>'))
USD_STAGE_TYPE = 'BifrostUsd::Stage'
# Inputs with no source in Maya, a value of their own, or a node inside the graph feeding them: Define Mapping
# leaves them out, and they never block Save.
LEFT_OUT_WIRING = ('not_wired', 'value', 'not_exposed')
WIRED_STATES = ('Wired', 'USD paired')
RETAINED_PRIM_STATUS = 'Prim path set · No Stage'
MATCHED_PRIM_STATUS = 'Prim found · No Stage'
MISSING_SOURCE_STATES = ('No source in Maya', 'Partial Maya wiring')
OMITTED_USD_STATES = ('USD pair incomplete', 'Choose object')
USD_ATTENTION_STATES = (*OMITTED_USD_STATES, 'Choose prim type', 'USD source incomplete')


# Bifrost definition identities and their semantic ports. Instance and published input names are graph addresses.
_USD_PATH_READERS = {
    'USD::Prim::get_prim_at_path': 'path',
    'USD::Attribute::get_usd_attribute_value': 'prim_path',
}


_USD_VNN_PORTS = {
    'Core::Graph::pass': (('input',), ('output',)),
    'Core::Type_Conversion::to_float': (('from',), ('float',)),
    'Core::Logic::if': (('condition', 'true_case', 'false_case'), ('output',)),
    'Core::Logic::equal': (('first', 'second'), ('output',)),
    'Core::String::string_empty': (('string',), ('empty',)),
    'USD::Prim::get_prim_at_path': (('stage', 'path'), ('prim',)),
    'USD::Prim::get_prim_type': (('prim',), ('type_name',)),
    'USD::Attribute::get_usd_attribute_value': (('stage', 'prim_path', 'frame'), ('value', 'success')),
    'USD::Stage::get_stage_metadata': (('stage',), ('value',)),
}
_USD_VNN_PATH_TYPES = {'string', 'BifrostUsd::Stage', 'BifrostUsd::Prim'}

# Known value operations through which the two sides of a fallback can be followed.
_FALLBACK_OPERATIONS = {
    'Core::Math::multiply', 'Core::Math::divide', 'Core::Math::add', 'Core::Math::subtract',
    'Core::Type_Conversion::to_float', 'Core::Logic::equal',
    *('Core::Conversion::scalar_to_vector' + n for n in '234'),
    *('Core::Conversion::vector' + n + '_to_scalar' for n in '234'),
}
_USD_XFORM_READER = 'USD::Prim::get_usd_geom_xform_vectors'


def usd_definition_name(kind):
    return kind.removeprefix('BifrostGraph,').replace(',', '::')


def usd_input_routes(document, target_name, inputs, load_reference=None, *, inspect_fallbacks=False):
    """Find Stage, prim-path and type relationships in one compound's wiring."""
    if not document:
        return []
    connections, incoming, nodes, literals, selectors, references = {}, {}, {}, {}, set(), {}

    def connect(source, destination):
        connections.setdefault(source, set()).add(destination)
        incoming.setdefault(destination, set()).add(source)

    def collect(compound, instance, active, visible=None):
        if id(compound) in active:
            return
        active = active | {id(compound)}
        definitions = {**(visible or {}), **{d['name']: d for d in compound.get('compounds', ())}}

        def endpoint(raw):
            owner, _, port = raw.partition('.')
            return (instance + (owner,) if owner else instance), port

        for edge in compound.get('connections', ()):
            connect(endpoint(edge['source']), endpoint(edge['target']))
        for port in compound.get('ports', ()):
            if port.get('portDirection') == 'input' and 'portDefault' in port:
                literals[(instance, port['portName'])] = port['portDefault']
        for node in compound.get('compoundNodes', ()):
            name, kind = node['nodeName'], node.get('nodeType', '')
            address = instance + (name,)
            if kind in definitions:
                collect(definitions[kind], address, active, definitions)
            else:
                kind = usd_definition_name(kind)
                nodes[address] = kind
                if kind and kind not in _USD_VNN_PORTS and not (
                        inspect_fallbacks and (kind in _FALLBACK_OPERATIONS or kind == _USD_XFORM_READER)):
                    references[address] = kind, active
                if kind == 'Core::Graph::pass':
                    connect((address, 'input'), (address, 'output'))
                elif inspect_fallbacks and not kind and node.get('valueType') == 'bool':
                    connect((address, 'value'), (address, 'output'))
                elif kind == 'Core::Logic::if':
                    selectors.add(address)
                    for port in ('true_case', 'false_case'):
                        connect((address, port), (address, 'output'))
        for value in compound.get('values', ()):
            if 'value' in value:
                literals[endpoint(value['valueName'])] = value['value']

    instance = target_name.strip('/')
    occurrence = next((node for node in document.get('compoundNodes', ()) if node['nodeName'] == instance), {})
    kind = occurrence.get('nodeType', '')
    target = next((definition for definition in document.get('compounds', ()) if definition['name'] == kind), None)
    if target is None and not kind:
        return []
    address = (instance,)
    if target is None:
        nodes[address] = usd_definition_name(kind)
        if nodes[address] not in _USD_VNN_PORTS:
            references[address] = nodes[address], set()
    else:
        collect(target, address, set())
    starts = {name: (address, name) for name in inputs}
    surface = set(starts.values())

    def reachable(edges, start, *, expand=None, stops=(), reader_value=False):
        pending, seen = [start], set()
        while pending:
            port = pending.pop()
            if port not in seen:
                seen.add(port)
                if expand and load_reference and port[0] in references:
                    kind, active = references[port[0]]
                    definition = load_reference(port[0], kind)
                    if definition is not None:
                        direction = 'input' if edges is connections else 'output'
                        if any(item['portName'] == port[1] and item['portDirection'] == direction
                               and item['portType'] == expand for item in definition.get('ports', ())):
                            del references[port[0]]
                            collect(definition, port[0], active)
                if port not in stops:
                    pending.extend(edges.get(port, ()))
                    if reader_value and nodes.get(port[0]) == 'Core::Type_Conversion::to_float' and port[1] == 'from':
                        pending.append((port[0], 'float'))
        return seen

    def leaf_sources(port, expand=None):
        return {source for source in reachable(incoming, port, expand=expand) if source not in incoming}

    def origin(port, kind):
        leaves = leaf_sources(port, expand=kind if kind == USD_STAGE_TYPE else None)
        if len(leaves) == 1:
            source, = leaves
            if source in surface and inputs[source[1]] == kind:
                return source
        return None

    def constant(port):
        leaves = leaf_sources(port)
        if len(leaves) == 1:
            source, = leaves
            if source not in surface:
                return literals.get(source)
        return None

    def positive_decisions(signal):
        pending, seen = [signal], set()
        while pending:
            endpoint = pending.pop()
            if endpoint in seen:
                continue
            seen.add(endpoint)
            node, port = endpoint
            if node in selectors:
                if port == 'condition':
                    yield node
                    continue
                if port == 'false_case':
                    continue
                if port == 'true_case':
                    other = node, 'false_case'
                    if other in incoming and constant(other) not in (False, 'false', '0'):
                        continue
                    if other not in incoming and literals.get(other, False) not in (False, 'false', '0'):
                        continue
            pending.extend(connections.get(endpoint, ()))

    def schemas_at(lookup, values):
        schemas = set()
        for node, port in reachable(connections, (lookup, 'prim'), expand=None):
            if nodes.get(node) != 'USD::Prim::get_prim_type' or port != 'prim':
                continue
            for comparison, side in reachable(connections, (node, 'type_name'), expand=None):
                if nodes.get(comparison) != 'Core::Logic::equal' or side not in ('first', 'second'):
                    continue
                if not any((decision, 'true_case') in values and (decision, 'false_case') not in values
                           and connections.get((decision, 'output')) for decision in positive_decisions((comparison, 'output'))):
                    continue
                schema = constant((comparison, 'second' if side == 'first' else 'first'))
                if isinstance(schema, str) and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', schema):
                    schemas.add(schema)
        return schemas

    def related_inputs(reader):
        matches = set()
        success = reachable(connections, (reader, 'success'))
        for selector, side in reachable(connections, (reader, 'value'), reader_value=True):
            if selector in selectors and side == 'true_case' and (selector, 'condition') in success:
                matches.update(source[1] for source in reachable(incoming, (selector, 'false_case')) & surface)
        return matches

    def stage_default_fallback(port, stage):
        found = False
        for node, name in leaf_sources(port):
            if (name == 'value' and nodes.get(node) == 'USD::Stage::get_stage_metadata'
                    and origin((node, 'stage'), USD_STAGE_TYPE) == stage):
                found = True
            elif ((node, name) not in surface and (node, name) in literals and literals[(node, name)] == ''):
                continue
            elif node in selectors and name in ('true_case', 'false_case') and (node, name) not in literals:
                continue  # An unbound branch of the string selector has the empty type default.
            else:
                return False
        return found

    def uses_stage_default(start, path_trace, stage, readers):
        guards = set()
        for selector in tuple(selectors):
            false_case = selector, 'false_case'
            if false_case not in path_trace or origin(false_case, 'string') != start:
                continue
            conditions = leaf_sources((selector, 'condition'))
            if len(conditions) != 1:
                continue
            (test, name), = conditions
            if (name == 'empty' and nodes.get(test) == 'Core::String::string_empty'
                    and origin((test, 'string'), 'string') == start
                    and stage_default_fallback((selector, 'true_case'), stage)):
                guards.add((selector, 'output'))
        return bool(guards) and not reachable(connections, start, stops=guards) & readers

    if inspect_fallbacks:
        for name, pin in starts.items():
            reachable(connections, pin, expand=inputs[name])
        for node in selectors:
            condition, output = (node, 'condition'), (node, 'output')
            fixed = constant(condition)
            if condition in incoming and fixed is None:
                continue  # A public switch or a computed predicate can still change.
            active = {'true': 'true_case', '1': 'true_case', 'false': 'false_case', '0': 'false_case'}.get(str(fixed).lower())
            for side in ('true_case', 'false_case'):
                if side != active:
                    connections[node, side].discard(output)
                    incoming[output].discard((node, side))

    routes, path_readers = [], {}
    for prim, start in starts.items():
        if inputs[prim] != 'string':
            continue
        path_trace = reachable(connections, start, expand='string')
        stages, schemas, times, related = set(), set(), set(), set()
        reader_paths = {(node, port) for node, port in path_trace if _USD_PATH_READERS.get(nodes.get(node)) == port}
        values = set()
        for node, _ in reader_paths:
            output = 'prim' if nodes[node] == 'USD::Prim::get_prim_at_path' else 'value'
            values.update(reachable(connections, (node, output), reader_value=True))
        for node, _ in reader_paths:
            stages.add(origin((node, 'stage'), USD_STAGE_TYPE))
            if nodes[node] == 'USD::Prim::get_prim_at_path':
                schemas.update(schemas_at(node, values))
            else:
                time = origin((node, 'frame'), 'float')
                if time is not None:
                    times.add(time)
                related.update(related_inputs(node))
        if len(stages) == 1 and None not in stages:
            stage, = stages
            route = dict(stage=stage[1], prim=prim, schema=next(iter(schemas)) if len(schemas) == 1 else None,
                         conflict=len(schemas) > 1, optional=uses_stage_default(start, path_trace, stage, reader_paths),
                         related_inputs=tuple(sorted(related)))
            if len(times) == 1:
                route['time'] = next(iter(times))[1]
            routes.append(route)
            if inspect_fallbacks:
                path_readers[prim] = {node for node, _ in reader_paths}
    if inspect_fallbacks and routes:
        # Only the current target is in this index. The runtime proof never becomes a saved preset claim.
        for route in routes:
            readers = path_readers[route['prim']].copy()
            # Optional paths can read a default from this very Stage when the artist selects the primary prim.
            if not route['optional']:
                for other in routes:
                    if other['optional'] and other['stage'] == route['stage']:
                        readers.update(path_readers[other['prim']])
            prims = {(node, 'prim') for node in readers if nodes[node] == 'USD::Prim::get_prim_at_path'}
            xforms = {node for node, kind in nodes.items() if kind == _USD_XFORM_READER
                      and (sources := leaf_sources((node, 'prim'))) and sources <= prims}
            guards = {selector for reader in readers | xforms for selector in positive_decisions((reader, 'success'))}
            route['fallback_inputs'] = usd_fallback_ports(connections, nodes, selectors, address, inputs, readers,
                                                         guards, literals, positive_decisions)
    return routes


def usd_fallback_ports(connections, nodes, selectors, address, inputs, readers, guards, literals, positive_decisions):
    """Witness the non-USD arm of an output-producing switch on this Stage. Opaque operations stop the proof."""
    forward = {src: set(targets) for src, targets in connections.items()}
    reverse = {}
    for src, targets in connections.items():
        for dst in targets:
            reverse.setdefault(dst, set()).add(src)
    # A fan-in child is an operand too. Use the actual wired pins, including user-named children.
    operands, results = {}, {}
    for ends, grouped in ((reverse, operands), (forward, results)):
        for pin in ends:
            if nodes.get(pin[0]) in _FALLBACK_OPERATIONS:
                grouped.setdefault(pin[0], []).append(pin)
    for node, pins in operands.items():
        for pin in pins:
            for result in results.get(node, ()):
                forward.setdefault(pin, set()).add(result)
                reverse.setdefault(result, set()).add(pin)

    def walk(edges, starts, *, include_conditions=False):
        seen, pending = set(), list(starts)
        while pending:
            pin = pending.pop()
            if pin not in seen:
                seen.add(pin)
                pending.extend(edges.get(pin, ()))
                if include_conditions and pin[0] in selectors and pin[1] == 'output' and len(edges.get(pin, ())) == 2:
                    pending.append((pin[0], 'condition'))
        return seen

    usd_values = walk(forward, [(node, 'prim' if nodes[node] == 'USD::Prim::get_prim_at_path' else 'value')
                                for node in readers])
    policy_guards = set()
    for node, port in usd_values:
        if nodes.get(node) == 'Core::Logic::equal' and port in ('first', 'second'):
            opposite = node, 'second' if port == 'first' else 'first'
            if opposite in literals and opposite not in reverse:
                policy_guards.update(positive_decisions((node, 'output')))
    exposed = {(address, name) for name in inputs}
    switches = {(address, name) for name, dtype in inputs.items() if dtype == 'bool'}
    outputs = [pin for pin in reverse if pin[0] == address and pin not in exposed]
    used = walk(reverse, outputs, include_conditions=True)
    fallback = set()
    for node in selectors:
        if (node, 'output') not in used:
            continue
        yes, no = (node, 'true_case'), (node, 'false_case')
        if not {yes, no} <= reverse.get((node, 'output'), set()):
            continue
        # The reader can select by success, or a compound may explicitly switch between USD and Maya.
        # A policy comparison may select a literal, with an artist value on the other arm.
        choices = []
        if node in guards or (node in policy_guards and yes in literals and yes not in reverse):
            choices.append((no, yes))
        if (yes in usd_values) != (no in usd_values) and walk(reverse, [(node, 'condition')]) & switches:
            choices.append((no, yes) if yes in usd_values else (yes, no))
        for alternate, primary in choices:
            owners = walk(reverse, [alternate]) & exposed
            if owners:
                fallback.update(name for _, name in owners - walk(reverse, [primary]))
    return tuple(sorted(fallback))


def usd_vnn_definition(c, graph, instance, kind, *, inspect_fallbacks=False):
    """Read the part of a published VNN definition reached from typed USD controls."""
    def call(command, path, **flags):
        try:
            return command(graph, path, **flags)
        except RuntimeError:
            return None

    def node(path, **flags):
        return call(c.vnnNode, path, **flags)

    def compound(path, **flags):
        return call(c.vnnCompound, path, **flags)

    def surface(path):
        own = path.rsplit('/', 1)[-1] + '.'
        ports = []
        for direction in ('input', 'output'):
            for raw in query_list(node(path, listPorts=True, **{direction + 'Port': True})):
                name = raw.removeprefix(own)
                dtype = node(path, queryPortDataType=name)
                ports.append(dict(portName=name, portType=dtype, portDirection=direction))
        return ports

    def collect(path, kind, active, ports, raw_nodes=None):
        own = path.rsplit('/', 1)[-1]
        if kind in active:
            return None
        # Nested ports are exposed independently of the parent-side wiring.
        raw_nodes = compound(path, listNodes=True) if raw_nodes is None else raw_nodes
        if raw_nodes is None:
            return None
        names = {name.rsplit('/', 1)[-1] for name in query_list(raw_nodes)}
        boundary = {port['portName'] for port in ports}
        children, definitions, constants, links, seen = {}, [], [], set(), set()
        terminals = set()
        todo = []

        def endpoint(raw):
            owner, _, pin = raw.rsplit('/', 1)[-1].partition('.')
            if not pin:
                return '.' + owner if owner in boundary else None
            if owner == own:
                return '.' + pin if pin in boundary else None
            if owner in names:
                return owner + '.' + pin
            return None

        def edge(source, destination):
            if source and destination:
                links.add((source, destination))
                for item in (source, destination):
                    child = item.split('.', 1)[0]
                    if child and child not in seen:
                        todo.append(child)

        for pin in ports:
            if inspect_fallbacks or pin['portType'] in _USD_VNN_PATH_TYPES:
                port = pin['portName']
                for raw in query_list(compound(path, listNodes=True, connectedTo=port)):
                    peer = endpoint(raw)
                    if pin['portDirection'] == 'input':
                        edge('.' + port, peer)
                    else:
                        edge(peer, '.' + port)

        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            child = path + '/' + name
            fqn = node(child, queryTypeName=True)
            if not fqn:
                if fqn == '':
                    if inspect_fallbacks and any(src == name + '.output' for src, dst in links) and any(
                            p['portName'] == 'value' and p['portDirection'] == 'input' and p['portType'] == 'bool'
                            for p in surface(child)):
                        edge(name + '.value', name + '.output')
                        for raw in query_list(node(child, listConnectedNodes=True, connectedTo='value')):
                            edge(endpoint(raw), name + '.value')
                        constants.append(dict(valueName=name + '.value', value=node(child, queryPortDefaultValues='value')))
                    else:
                        terminals.add(name)
                continue
            semantic = usd_definition_name(fqn)
            if inspect_fallbacks and semantic in _FALLBACK_OPERATIONS:
                child_ports = surface(child)
                inputs = [p['portName'] for p in child_ports if p['portDirection'] == 'input']
                outputs = [p['portName'] for p in child_ports if p['portDirection'] == 'output']
                for port in tuple(inputs):
                    inputs.extend(port + '.' + p.rsplit('.', 1)[-1] for p in query_list(node(child, listPortChildren=port)))
            elif inspect_fallbacks and semantic == _USD_XFORM_READER:
                inputs, outputs = ('prim',), ('success',)
            elif semantic in _USD_VNN_PORTS:
                inputs, outputs = _USD_VNN_PORTS[semantic]
            else:
                raw_nested = compound(child, listNodes=True)
                if not raw_nested:
                    continue
                child_ports = surface(child)
                if not inspect_fallbacks and not any(port['portType'] in _USD_VNN_PATH_TYPES for port in child_ports):
                    continue
                definition = collect(child, fqn, active | {kind}, child_ports, raw_nested)
                if definition is None:
                    continue
                fqn = definition['name']
                definitions.append(definition)
                inputs = {link['source'][1:] for link in definition['connections'] if link['source'].startswith('.')}
                outputs = {link['target'][1:] for link in definition['connections'] if link['target'].startswith('.')}
            children[name] = fqn
            for port in inputs:
                sources = query_list(node(child, listConnectedNodes=True, connectedTo=port))
                if sources:
                    for raw in sources:
                        edge(endpoint(raw), name + '.' + port)
                elif semantic in ('Core::Logic::equal', 'Core::Logic::if'):
                    value = node(child, queryPortDefaultValues=port)
                    if isinstance(value, str):
                        constants.append(dict(valueName=name + '.' + port, value=value))
            for port in outputs:
                for raw in query_list(node(child, listConnectedNodes=True, connectedTo=port)):
                    edge(name + '.' + port, endpoint(raw))
        def terminal_port(address):
            owner, _, port = address.partition('.')
            return '.' + port if owner in terminals and port in boundary else address

        return dict(name=path, ports=ports, compounds=definitions, values=constants,
                    compoundNodes=[dict(nodeName=name, nodeType=fqn) for name, fqn in children.items()],
                    connections=[dict(source=terminal_port(src), target=terminal_port(dst)) for src, dst in sorted(links)])

    path = '/' + '/'.join(instance)
    return collect(path, kind, set(), surface(path))


def discover_usd_inputs(commands, graph, compound, inputs, document=None, reference_cache=None, *, inspect_fallbacks=False):
    if USD_STAGE_TYPE not in inputs.values() or 'string' not in inputs.values():
        return []
    if reference_cache is None:
        reference_cache = {}
    try:
        if document is None:
            # The plan shares its root document and published definitions across instances of this graph.
            if None not in reference_cache:
                reference_cache[None] = graph_layout_document(commands, graph)
            document = reference_cache[None]
        def load_reference(instance, kind):
            if kind not in reference_cache:
                reference_cache[kind] = usd_vnn_definition(commands, graph, instance, kind, inspect_fallbacks=inspect_fallbacks)
            return reference_cache[kind]
        return usd_input_routes(document, compound, inputs, load_reference, inspect_fallbacks=inspect_fallbacks)
    except (AttributeError, KeyError, RuntimeError, TypeError, ValueError):
        return []


def feeding_node(row):
    """The root node feeding an input, by name; 'A node' when its name is unknown, None when no node feeds it. An I/O
    terminal, such as a dragged Input by path node, has no type and is a graph input, as the Target list counts it."""
    refs = [ref for part in row['input'].get('contributions', ()) for ref in part['sources'] or ()
            if ref.get('kind') == 'root_node' and ref.get('type_name')]
    if not refs:
        return None
    return (refs[0].get('node') or '').lstrip('/') or 'A node'


def same_graph_output(row):
    return (row.get('chain') or {}).get('source', {}).get('provider') == 'bifrost'


def usd_source_input(row, *, include_unwired=True):
    if 'usd' in row:
        return not row['usd'].get('internal_only')
    if row.get('usd_reader_input'):
        return True
    item = row['input']
    # An unused Stage or Prim port is eligible under Show All, but its type alone needn't promote the node.
    return (item['type'] in (USD_STAGE_TYPE, 'BifrostUsd::Prim') and not feeding_node(row)
            and (include_unwired or item.get('mode') != 'empty'))


def input_wiring(row):
    """How a captured input is wired at the graph root: 'wired', 'not_wired' (a graph input reaches it but nothing in
    Maya feeds that), 'value' (nothing feeds it), 'not_exposed' (a node feeds it and capture cannot take that over), or
    None for anything else, which keeps its own detail."""
    item = row['input']
    if row['status'] == 'complete':
        return 'wired'
    if row.get('missing_source'):
        return 'not_wired'
    if item.get('mode') == 'empty':
        return 'value'
    if (item.get('mode') in ('direct', 'fanin') and item.get('connections_known', True) and feeding_node(row)
            and (fillable_type(item['type']) or typed_port(item['type']))):
        return 'not_exposed'
    return None


def unwired_graph_ports(row):
    """The missing graph feeds of a No source in Maya row. One graph port can feed several target inputs."""
    if 'missing_array_ports' in row:
        return row['missing_array_ports']
    return [ref['port'] for part in row['input'].get('contributions', ()) for ref in part['sources'] or ()
            if ref.get('kind') == 'graph_input' or ref.get('provenance', {}).get('state') == 'unconnected']


def unwired_hint(row):
    """What wires an unwired input: a Maya attribute into its graph input, or into its port where it has none."""
    exposed = unwired_graph_ports(row)
    return ('Connect a source to graph input {} in Maya, then drop the graph again.'
            .format(exposed[0] if exposed else row['input']['port']))


class CaptureDraft:
    """Transient coverage of one compound; omissions never erase observed routes. Inputs with nothing to learn from
    are left out, and a USD pair goes with the object it pairs with."""

    def __init__(self, graph, target, rows, blockers, match_retained=None):
        self.graph = graph
        self._target, self._rows = deepcopy(target), deepcopy(rows)
        self._blockers = list(blockers)
        self._widened = {}  # The captured row of each input widened to Mesh or curve.
        self._pairing = {}  # Author's association for each prim path, when wiring doesn't identify one.
        self._prim_types = {}  # Empty string is the author's explicit Any prim choice.
        self._matched_prims = {}
        self.stage_read_only = {row['usd']['stage']: row['usd'].get('read_only', True) for row in self._rows
                                if row.get('usd', {}).get('half') == 'stage'}
        self._included = {row['input']['port']: (not row['usd'].get('retained_path') if 'usd' in row
                                                else input_wiring(row) not in LEFT_OUT_WIRING)
                          for row in self._rows}
        if match_retained:
            matches = {}
            for row in self._rows:
                usd = row.get('usd', {})
                if usd.get('half') != 'prim' or not usd.get('retained_path'):
                    continue
                key = usd['prim']
                pair = self.usd_pairs(consider_retained=(key,))[key]
                if pair['prim_type'] and not pair['problem'] and not pair.get('conflict') and pair['choices'] is None:
                    filename = match_retained(graph, usd['retained_path'], pair['prim_type'])
                    if filename:
                        matches[key] = (pair['prim_type'], filename)
            if matches:
                # Only verified paths may compete for the same Maya fallback.
                together = self.usd_pairs(consider_retained=matches)
                for key, match in matches.items():
                    if together[key]['choices'] is None and together[key]['prim_type'] == match[0]:
                        self._matched_prims[key] = match
                        self._included[key] = True

    @property
    def capture_mode(self):
        """Every draft captures direct sources; scripts that filter drafts by mode still read this."""
        return 'direct_sources'

    @property
    def target(self):
        return deepcopy(self._target)

    @property
    def rows(self):
        pairs = self.usd_pairs()
        return [dict(deepcopy(row), included=self._effective(row, pairs), usd_sample=self._sample(row, pairs))
                for row in self._rows]

    @staticmethod
    def _sample(row, pairs):
        return bool(row.get('usd_sample') or any(pairs.get(key, {}).get('time') for key in row.get('sample_paths', ())))

    def start_target_selection(self):
        """Choose the external mappings for a new authoring session; return the target's initial list group."""
        for row in self._rows:
            if 'usd' not in row:
                self._included[row['input']['port']] = bool(row.get('chain') and input_wiring(row) == 'wired'
                                                            and not same_graph_output(row))
            elif row['usd'].get('retained_path'):
                self._included[row['input']['port']] = row['usd']['prim'] in self._matched_prims
        pairs = self.usd_pairs()
        for pair in pairs.values():
            self._included[pair['prim']] = ((not pair.get('retained_path') or 'matched_file' in pair) and not pair['problem']
                                            and not pair['pending'] and pair['prim_type'] is not None)
        if any(self._effective(row, pairs) for row in self._rows) and self.ready:
            return 0  # A complete external mapping, including a qualified USD pair.
        if any(usd_source_input(row, include_unwired=False) for row in self._rows):
            return 1  # Keep a pair, reader or wired USD input visible while the author resolves it.
        return 2

    def _index(self, port):
        return next(index for index, row in enumerate(self._rows) if row['input']['port'] == port)

    def _left_out(self, row, pairs):
        """Nothing to learn from, or a USD pair that is incomplete or waits for its object."""
        if self._sample(row, pairs):
            return True  # The pair owns this control; never capture its authored driver as another source.
        if 'usd' in row:
            pair = pairs[row['usd']['prim']]
            return bool(pair['problem'] or pair['pending'] and not pair.get('retained_path'))
        return same_graph_output(row) or input_wiring(row) in LEFT_OUT_WIRING

    def _effective(self, row, pairs):
        if row.get('usd', {}).get('half') == 'stage':
            return any(self._included[pair['prim']] and not pair['problem'] and not pair['pending']
                       for pair in pairs.values() if pair['stage'] == row['input']['port'])
        return self._included[row['input']['port']] and not self._left_out(row, pairs)

    def maya_roles(self):
        """The objects a USD pair can belong to: the Maya roles of the included wired inputs, grouped as the preset
        groups them, each with its label, its mapped inputs and a key that lasts while other rows change."""
        chains = [row['chain'] for row in self._rows if 'usd' not in row and not row.get('sample_paths') and row['chain'] is not None
                  and self._effective(row, {})]
        try:
            preset = grouped_preset(None, chains, target_kind=self._target.get('kind', 'compound'))
        except (KeyError, ValueError):
            return []
        labels, found, roles = object_role_labels(preset['sources']), {chain['port']: chain for chain in chains}, []
        for role in preset['sources']:
            ports = [mapping['port'] for mapping in preset['mappings'] if mapping['source'] == role['id']]
            if usd_pair_role(role) and ports:
                key = ('object', source_group_identity(found[ports[0]]['source'])) if 'nodes' in role else ('port', ports[0])
                hints = {row['prim_type_hint'] for row in self._rows
                         if row.get('prim_type_hint') and row['input']['port'] in ports}
                roles.append({'key': key, 'label': labels[role['id']], 'ports': ports,
                              'prim_type_hint': next(iter(hints)) if len(hints) == 1 else None})
        return roles

    def usd_pairs(self, *, consider_retained=()):
        """Bind each witnessed prim path to a compatible captured source, or keep it as its own USD object."""
        pairs = {}
        for row in self._rows:
            if row.get('usd', {}).get('half') == 'prim':
                facts = {key: value for key, value in row['usd'].items() if key != 'half'}
                key = facts['prim']
                pairs[key] = dict(facts, role=None, own=False, pending=False, choices=None)
                if facts.get('declare_type'):
                    pairs[key]['prim_type'] = self._prim_types.get(key, facts.get('schema_hint'))
        # A path without a Stage claims no fallback object or sample clock until the author includes it.
        complete = [key for key, pair in pairs.items() if not pair['problem']
                    and (key in consider_retained or not pair.get('retained_path') or self._included[key])]
        roles = self.maya_roles() if complete else []
        matches = {}
        for key in complete:
            pair = pairs[key]
            related = set(pair.get('related_inputs', ()))
            wired_roles = [role for role in roles if related.intersection(role['ports'])]
            matches[key] = wired_roles
        claims = {}
        for found in matches.values():
            if len(found) == 1:
                role_key = found[0]['key']
                claims[role_key] = claims.get(role_key, 0) + 1
        choices = []
        for key in complete:
            pair, found = pairs[key], matches[key]
            if len(found) == 1 and claims[found[0]['key']] == 1:
                pair['role'] = found[0]
            elif not found:
                pair['own'] = True  # No witnessed Maya fallback: this is an independent USD source.
            else:
                choices.append(key)
        # Reserve valid explicit bindings before drawing any dropdown. Row order cannot transfer an object.
        owners = {p['role']['key']: key for key, p in pairs.items() if p['role']}
        for key in choices:
            requested = self._pairing.get(key)
            role = next((r for r in matches[key] if r['key'] == requested), None)
            if role and requested not in owners:
                pairs[key]['role'] = role
                owners[requested] = key
        for key in choices:
            pair = pairs[key]
            available = [r for r in matches[key] if owners.get(r['key'], key) == key]
            if not pair['role']:
                if self._pairing.get(key) == 'own' or not available or pair['prim_type'] is None:
                    pair['own'] = True
                else:
                    pair['pending'] = True
            pair['choices'] = available or None
        for key, pair in pairs.items():
            if (pair.get('declare_type') and key not in self._prim_types and pair['prim_type'] is None
                    and not pair.get('conflict') and pair['role']):
                pair['prim_type'] = pair['role']['prim_type_hint']
            match = self._matched_prims.get(key)
            if match and (pair['prim_type'] == match[0] or not self._included[key] and key not in self._prim_types):
                pair['matched_file'] = match[1]
        cameras = [pairs[key] for key in complete if pairs[key]['prim_type'] == 'Camera' and pairs[key].get('sample_port')]
        for pair in cameras:
            # Independently selectable cameras cannot each manage the same graph clock.
            if sum(other['sample_port'] == pair['sample_port'] for other in cameras) == 1:
                pair['file_only'] = True
                pair['time'] = pair['sample_port']
        return pairs

    def set_prim_type(self, key, schema_name):
        pair = self.usd_pairs().get(key)
        if not pair or not pair.get('declare_type'):
            raise ValueError('Choose an empty USD pair to declare its prim type.')
        if not isinstance(schema_name, str) or schema_name and not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', schema_name):
            raise ValueError('Enter a USD prim type name, such as Mesh, or select Any prim.')
        if pair['own'] and pair['choices'] is not None:
            self._pairing[key] = 'own'
        self._prim_types[key] = schema_name

    def set_pairing(self, prim_port, choice):
        """The author's pick of the object an ambiguous USD pair belongs to: an offered role key, 'own', or None."""
        pair = self.usd_pairs().get(prim_port)
        if (pair is None or pair['choices'] is None
                or not (choice is None or choice == 'own'
                            or choice in [role['key'] for role in pair['choices']])):
            raise ValueError('Choose one of the objects offered for this USD pair.')
        if choice is None:
            self._pairing.pop(prim_port, None)
        else:
            self._pairing[prim_port] = choice

    def row_state(self, row, pairs=None):
        """A row's Status text, the tooltip that explains it (None keeps the default), and whether it is left out."""
        pairs = self.usd_pairs() if pairs is None else pairs
        port = row['input']['port']
        if row.get('usd_sample'):
            return 'USD sample time', 'Recorded with the camera capability; existing values and connections are preserved.', True
        if 'usd' in row:
            if row.get('shared_prims'):
                if self._effective(row, pairs):
                    paths = ', '.join(key for key in row['shared_prims'] if self._included.get(key)
                                      and not pairs[key]['pending'] and not pairs[key]['problem'])
                    if row['input']['mode'] == 'empty':
                        return 'Stage unwired', f'Choosing a USD source and clicking Connect wires this stage input for {paths}.', False
                    return 'USD paired', f'This stage input supplies {paths}.', False
                return 'Not mapped', 'Include a prim path to use its Stage.', False
            pair = pairs[row['usd']['prim']]
            if pair['problem']:
                return 'USD pair incomplete', pair['problem'], True
            retained = pair.get('retained_path')
            if pair['pending']:
                return 'Choose object', 'Choose the object this USD pair belongs to.', not retained
            if pair['prim_type'] is None and (not retained or self._included[pair['prim']]):
                return 'Choose prim type', 'Choose the USD prim type this compound reads, or select Any prim.', False
            if retained and row['usd']['half'] == 'prim':
                if pair.get('matched_file'):
                    return (MATCHED_PRIM_STATUS, '{} in {}. Include offers this saved prim in Make Connections.'.format(
                        retained, pair['matched_file']), False)
                return (RETAINED_PRIM_STATUS,
                        'Include to choose a USD source in Make Connections. Leave unchecked to keep the path on the compound.', False)
            return ('USD paired' if self._effective(row, pairs) else 'Not mapped'), pair.get('stage_note'), False
        wiring = input_wiring(row)
        if wiring == 'not_wired':
            return ('Partial Maya wiring' if row.get('partially_wired') else 'No source in Maya'), unwired_hint(row), True
        if wiring == 'value':
            if usd_source_input(row):
                return 'USD source incomplete', f'Connect a supported USD source to {port} in Bifrost, then drop the graph again.', True
            return 'Value', (f'{port} uses its own value. To map it, connect a compatible source in Bifrost '
                             'and drop the graph again.'), True
        if row.get('usd_reader_input') and row['status'] != 'complete':
            return 'USD source incomplete', row.get('usd_reader_issue') or row['detail'], True
        if wiring == 'not_exposed':
            return 'Not exposed', (f'{feeding_node(row)} feeds {port} inside the graph. PC cannot map this wire. '
                                   'Connect a supported source and drop the graph again.'), True
        if not self._included[port] and not same_graph_output(row):
            return 'Not mapped', None, False
        if wiring == 'wired':
            chain = row['chain']
            typed = (chain is not None and typed_port(chain['port_type'])
                     and chain['source'].get('provider') not in ('native', 'usd', 'usd_attribute'))
            hint = (f"Both ports use {chain['port_type']}. Inspect the source output in Bifrost to check its contents."
                    if typed else None)
            if same_graph_output(row):
                hint = row.get('usd_reader_issue') or hint
                return 'Wired', 'Edit this internal connection in Bifrost.' + (' ' + hint if hint else ''), True
            return 'Wired', hint, False
        return row['detail'], None, False

    def source_text(self, row, pairs=None):
        """The Source cell: the captured source; for a USD pair, its example file and object, or its prim and type."""
        pairs = self.usd_pairs() if pairs is None else pairs
        pair = pairs.get(row.get('usd', {}).get('prim'))
        if row.get('shared_prims'):
            return 'USD stage'
        if pair and not pair['problem']:
            if pair.get('retained_path') and row['usd']['half'] == 'prim':
                return pair['retained_path']
            if pair.get('declare_type'):
                if row['usd']['half'] == 'prim':
                    return 'Choose prim type…' if pair['prim_type'] is None else pair['prim_type'] or 'Any prim'
                return 'Saved USD source chosen by artist' + (', with ' + pair['role']['label'] if pair['role'] else '')
            if row['usd']['half'] == 'prim':
                return '{} ({})'.format(pair['path'], pair['prim_type'] or 'untyped')
            owner = pair['role']['label'] if pair['role'] else readable_name(pair['prim_type'] or pair['prim']) if pair['own'] else None
            return os.path.basename(pair['file']) + (', with ' + owner if owner else '')
        label = input_use_label(row)
        return 'This graph\n' + label if same_graph_output(row) else label

    def observed_row(self, port):
        """The row as capture found it, before any widening."""
        return deepcopy(self._widened.get(port) or self._rows[self._index(port)])

    def widens(self, row):
        """A captured single mesh or curve on an Object input can become Mesh or curve."""
        chain = self.observed_row(row['input']['port'])['chain']
        return (chain is not None and chain['port_type'] == 'Object'
                and 'slot_index' not in chain
                and chain['source'].get('provider') == 'native' and len(chain['source']['node_types']) == 1
                and not chain['source'].get('merge'))

    def widened(self, port):
        return port in self._widened

    def set_widened(self, port, widened):
        """Let a captured single mesh or curve take either kind, keeping its port and settings, for a compound that
        accepts both; False puts the captured row back. The captured import proved the port."""
        row = next((row for row in self._rows if row['input']['port'] == port), None)
        if row is None or type(widened) is not bool or not self.widens(row):
            raise ValueError('Only a captured single mesh or curve on an Object input takes Mesh or curve.')
        if widened == self.widened(port):
            return
        if not widened:
            self._rows[self._index(port)] = self._widened.pop(port)
            return
        observed = row['chain']
        source = {'provider': 'native', 'node_types': list(EITHER_GEOMETRY), 'attribute': EITHER_ATTRIBUTE}
        if observed['source'].get('settings'):
            source['settings'] = deepcopy(observed['source']['settings'])
        self._widened[port] = deepcopy(row)
        row.update(status='complete', detail='Takes a mesh or a curve; the captured one proved the import.',
                   chain=dict(deepcopy(observed), source=source))

    def geometry_state(self, port):
        """What the Settings box can change for one input, so its Cancel can put it back: the row, and the captured
        row a widening keeps."""
        return deepcopy((self._rows[self._index(port)], self._widened.get(port)))

    def restore_geometry_state(self, port, state):
        row, widened = deepcopy(state)
        self._rows[self._index(port)] = row
        if widened is None:
            self._widened.pop(port, None)
        else:
            self._widened[port] = widened

    def setting_families(self, row):
        """The mesh or curve kinds whose import settings this row's source takes; none for any other source."""
        chain = row['chain']
        if chain is None or chain['source'].get('provider') != 'native':
            return []
        return [family for family in chain['source']['node_types'] if family in NATIVE_SETTINGS]

    def set_setting(self, port, key, value):
        """State one import setting; Connect applies every stated one, even at Bifrost's default."""
        row = next((row for row in self._rows if row['input']['port'] == port), None)
        families = self.setting_families(row) if row else []
        field = next((field for family in families for field in NATIVE_SETTINGS[family] if field['key'] == key), None)
        if field is None:
            raise ValueError('Only a mesh or curve input takes this import setting.')
        if not isinstance(value, str) or re.search(r'[;={}]', value):
            raise ValueError('{} cannot contain ; = {{ or }}.'.format(field['label']))
        problem = native_setting_problem(families, key, value)
        if problem:
            raise ValueError(problem)
        row['chain']['source'].setdefault('settings', {})[key] = value

    @property
    def omissions(self):
        return [row['input']['port'] for row in self.rows if not row['included']]

    def set_included(self, port, included):
        """Include or leave out one input; a USD pair's two inputs go together."""
        if port not in self._included or type(included) is not bool:
            raise ValueError('Choose a known logical input and an explicit inclusion state.')
        self._included[port] = included
        row = self._rows[self._index(port)]
        if row.get('usd', {}).get('half') == 'stage':
            for pair in self.usd_pairs().values():
                if pair['stage'] == port and not pair['problem'] and not pair['pending']:
                    self._included[pair['prim']] = included

    def capture_parts(self):
        """The included chains, and each complete USD pair with the input and object it goes with."""
        pairs = self.usd_pairs()
        chains = [deepcopy(row['chain']) for row in self._rows if 'usd' not in row and self._effective(row, pairs)]
        usd = []
        selected = [p for p in pairs.values() if not p['problem'] and not p['pending']
                    and p['prim_type'] is not None and self._included[p['prim']]]
        selected_ports = {p['prim'] for p in selected}
        for pair in selected:
            binding = {k: pair[k] for k in ('stage', 'prim', 'prim_type', 'file_only', 'time') if k in pair}
            if not self.stage_read_only[pair['stage']]:
                binding['read_only'] = False
            if pair.get('optional') and not pair['role']:
                binding['optional'] = True
            siblings = [port for port in pair.get('stage_paths', ()) if port not in selected_ports]
            if siblings:
                binding['siblings'] = siblings
            role = pair['role']
            label = pair['prim_type'] or pair['prim']
            usd.append({'usd': binding, 'port': role['ports'][0] if role else None,
                        'label': readable_name(label), 'key': role['key'] if role else None})
        return chains, usd

    def _preset(self):
        chains, usd = self.capture_parts()
        target = self._target
        return captured_preset(target['type_name'] if target['referenced'] else None,
                               chains, 'Graph Inputs' if target.get('kind') == 'graph' else target['compound'].lstrip('/'),
                               target.get('kind', 'compound'), usd)

    @property
    def problems(self):
        problems = list(self._blockers)
        pairs = self.usd_pairs()
        included = [row for row in self._rows if self._effective(row, pairs)]
        for pair in pairs.values():
            if pair.get('retained_path') and self._included[pair['prim']] and pair['pending']:
                problems.append('Choose the object for {}.'.format(pair['prim']))
            if pair.get('declare_type') and not pair['pending'] and pair['prim_type'] is None and self._included[pair['prim']]:
                problems.append('Choose a prim type for {}.'.format(pair['prim']))
        if not included:
            problems.append('Include at least one supported input.')
        problems.extend(row['input']['endpoint'] + ': ' + row['detail']
                        for row in included if row['status'] != 'complete')
        if not problems:
            try:
                self._preset()
            except ValueError as error:
                problems.append(str(error))
        return problems

    @property
    def ready(self):
        return not self.problems

    @property
    def needs_maya_wiring(self):
        """Show the wiring hint only when every inspected input has a value or a verified empty source."""
        return (not self._blockers
                and any(fillable_type(row['input']['type']) for row in self._rows)
                and all('usd' not in row and row['input'].get('connections_known')
                        and (row['input']['mode'] == 'empty' or row.get('missing_source') and not row.get('partially_wired'))
                        for row in self._rows))

    def value_preset(self):
        """Build an unsaved supported draft only after every included input passes."""
        problems = self.problems
        if problems:
            raise ValueError('Capture is incomplete:\n' + '\n'.join(problems))
        return self._preset()


def several_target_preset(drafts):
    """One preset from the checked targets' capture drafts, in list order. A Maya object
    that feeds several targets is one source, and so is a graph input, so the artist picks each once. An object whose
    USD pairs sit on two targets stays one source per target, since a source holds one pair."""
    if len(drafts) == 1:
        return drafts[0].value_preset()
    entries, parts = [], []
    for number, draft in enumerate(drafts, 1):
        if not joins_targets({'draft': draft}):
            raise ValueError('Graph Inputs is a target only on its own.')
        single = draft.value_preset()
        entry = dict(single['target'], id='target_{}'.format(number))
        entries.append(entry)
        parts.append((entry['id'],) + draft.capture_parts())
    paired = {}
    for identity, _, pairs in parts:
        for pair in pairs:
            if pair['key'] and pair['key'][0] == 'object':
                paired.setdefault(pair['key'][1], set()).add(identity)
    split = {path for path, owners in paired.items() if len(owners) > 1}
    chains, owners = [], []
    for identity, found, _ in parts:
        for chain in found:
            if source_group_identity(chain['source']) in split:
                chain['source']['grouping_key'] = (source_group_identity(chain['source']), identity)
            chains.append(chain)
            owners.append(identity)
    preset = grouped_preset(None, chains)
    for mapping, identity in zip(preset['mappings'], owners):  # grouped_preset adds one mapping per chain, in order.
        mapping['target'] = identity
    # Each other source has one input; one graph input takes one source, so its inputs share it.
    kept, shared = [], {}
    for role in preset['sources']:
        if 'nodes' in role or render_settings_role(role) or usd_attribute_role(role):
            kept.append(role)
            continue
        mapping = next(item for item in preset['mappings'] if item['source'] == role['id'])
        if 'slot_index' in mapping:
            kept.append(role)
            continue
        key = (mapping['graph_port'], json.dumps({k: v for k, v in role.items() if k not in ('id', 'label')}, sort_keys=True))
        if key in shared:
            mapping['source'] = shared[key]['id']
        else:
            shared[key] = role
            kept.append(role)
    preset['sources'] = kept
    for identity, _, pairs in parts:
        for pair in pairs:
            usd = dict(pair['usd'], target=identity)
            if pair['port'] is None:
                preset['format_version'] = 2
                count = sum(usd_object_role(role) for role in preset['sources']) + 1
                preset['sources'].append({'id': 'usd_object_{}'.format(count), 'label': pair['label'],
                                          'kind': 'usd_object', 'usd': usd})
                continue
            owner = next(mapping['source'] for mapping in preset['mappings']
                         if mapping['target'] == identity and mapping['port'] == pair['port'])
            next(role for role in preset['sources'] if role['id'] == owner)['usd'] = usd
    labels = object_role_labels(preset['sources'])
    for role in preset['sources']:
        role['label'] = labels[role['id']]
    result = {'format_version': preset['format_version'], 'name': '', 'targets': entries,
              'sources': preset['sources'], 'mappings': preset['mappings']}
    validate_preset(dict(result, name='Captured preset'))
    return result


def joins_targets(candidate):
    """Whether a listed root compound or built-in node can join other targets in one preset."""
    draft = candidate.get('draft') or candidate.get('capture_draft')
    target = getattr(draft, 'target', None) or {}
    return (draft is not None and target.get('kind', 'compound') == 'compound'
            and type(target.get('referenced')) is bool
            and (not target['referenced'] or bool(target.get('type_name'))))


def target_node_name(draft):
    """A checked target's node, as each of its rows names it when a preset holds several targets."""
    return draft.target['compound'].lstrip('/') or 'Graph Inputs'


def wired_count(candidate):
    """How many of a listed target's inputs are wired, and of how many, for its row in the Target list."""
    draft = candidate.get('draft') or candidate.get('capture_draft')
    if draft is not None:
        rows, pairs = [row for row in draft.rows if not row.get('usd_sample')], draft.usd_pairs()

        def wired(row):  # Its wiring, whether or not the author includes it.
            if row.get('usd', {}).get('declare_type'):
                return row['input']['mode'] == 'direct'
            return not pairs[row['usd']['prim']]['problem'] if 'usd' in row else input_wiring(row) == 'wired'
        return sum(map(wired, rows)), len(rows)
    inputs = [item for item in candidate.get('inputs') or () if fillable_type(item['type'])]
    mapped = len(candidate['preset']['mappings'])
    return mapped, max(mapped, len(inputs))


def native_source_names(value):
    if value is None:
        return []
    if not isinstance(value, (list, tuple)) or any(not isinstance(item, str) or not item for item in value):
        raise ValueError('Expected an ordered list of native source or port names.')
    return list(value)


def _not_compound_error(error, node):
    # Admit only the host's explicit leaf-node response; other query failures stay unavailable.
    return str(error).strip() == node + ' is not a compound name'


def input_target_reference(commands, graph, node, mismatch=ValueError):
    """Choose local-interface versus exact-definition binding for a root input target.

    Native leaf nodes have no compound reference flag. Their nonempty definition
    always requires the same exact match as a referenced compound.
    """
    try:
        kind = commands.vnnCompound(graph, node, specializedTypeName=True)
    except RuntimeError as error:
        if not _not_compound_error(error, node):
            raise
        definition = commands.vnnNode(graph, node, queryTypeName=True)
        if not isinstance(definition, str) or not definition.strip():
            raise ValueError('The selected input target definition is unavailable.')
        return True
    if not isinstance(kind, str) or not kind.strip():
        raise ValueError('The selected target kind is unavailable.')
    if kind not in ('Compound', 'AminoVnn_Compound'):
        raise mismatch('The selected target has no supported input interface.')
    referenced = commands.vnnCompound(graph, node, queryIsReferenced=True)
    if type(referenced) is not bool:
        raise ValueError('The selected target reference state is unavailable.')
    return referenced


def graph_layout_document(commands, graph):
    saved = json.loads(commands.getAttr(graph + '.saveContainerToJSON'))
    roots = saved.get('compounds', ()) if isinstance(saved, dict) else ()
    return roots[0] if roots else {}


def port_fold_values(instance):
    state = next((m for m in instance.get('metadata', ()) if m['metaName'] == 'PortExpandedState'), {})
    return {m['metaName']: m['metaValue'] for m in state.get('metadata', ())}


def graph_layout_ports(inputs, outputs, instance, layout_text, local):
    """Estimate native node bounds and socket heights in graph units, including collapsed port groups."""
    expanded = {key: value == '1' for key, value in port_fold_values(instance).items()}
    fanins = instance.get('fanInPortNames', {})
    rows = list(outputs)
    ports = {port: index for index, port in enumerate(rows)}
    if local and outputs:
        rows.append('+')  # Editable compounds have an add-output socket above the input section.

    def add_port(port, collapsed_row=None):
        if port not in inputs or port in ports:
            return
        ports[port] = len(rows) if collapsed_row is None else collapsed_row
        if collapsed_row is None:
            rows.append(port)
        for child in fanins.get(port, ()):
            address = port + '.' + child
            if collapsed_row is None and expanded.get(port, False):
                ports[address] = len(rows)
                rows.append(address)
            else:
                ports[address] = ports[port]

    def visit(items, collapsed_row=None):
        for item in items if isinstance(items, list) else ():
            if not isinstance(item, dict):
                continue
            if isinstance(item.get('port'), str):
                add_port(item['port'], collapsed_row)
            elif isinstance(item.get('group'), str):
                child_row = collapsed_row
                if child_row is None and 'condition' not in item:
                    group = item['group']
                    rows.append(group)
                    if not expanded.get(group, item.get('expanded', False)):
                        child_row = len(rows) - 1
                visit(item.get('items', ()), child_row)

    try:
        layout = json.loads(layout_text).get('NodeLayout', {})
    except (ValueError, AttributeError):
        layout = {}
    if not isinstance(layout, dict):
        layout = {}
    visit(layout.get('items', ()))
    if not layout.get('hideUndeclaredPorts'):
        for port in inputs:
            add_port(port)
    # At native scale the first socket center is 65 units below LayoutPos and the pitch is 24.
    # Allow for the node icon, variadic plus row and the title extending beyond the body.
    has_add_row = local or not instance or instance.get('nodeType') == 'Core::Array::build_array'
    height = 128 + 24 * (len(rows) + int(has_add_row))
    return height, {port: 65 + 24 * row for port, row in ports.items()}


def graph_input_positions(new, edges, sizes, pins, positions, input_groups):
    """Align new inputs to the existing input column and stagger linked helpers one column upstream."""
    body_gap, rise, clearance = 75, 30, 4
    pending = set(new)
    placed = {name: xy for name, xy in positions.items() if name not in pending}
    original_groups = set(input_groups).intersection(placed)
    result = {}
    upstream = {}
    for source, _, target, _ in edges:
        upstream.setdefault(target, []).append(source)

    def rectangles(name, x, y):
        width, height, title = sizes[name]
        yield x, y, width, height
        if title > width:
            # Long captions overhang the body and can pass above the next staggered node.
            yield x, y - 1, title, 21

    def pack(chain, x, preferred_y, anchor):
        # Keep the entire staircase together. Only its vertical origin needs to move to clear a neighbour.
        offsets = {}
        occupied = [r for n, (ox, oy) in placed.items() for r in rectangles(n, ox, oy)]
        blocked = []
        for index, n in enumerate(chain):
            if index:
                x -= sizes[n][0] + body_gap
            offsets[n] = (x, -index * rise)
            for nx, dy, w, h in rectangles(n, *offsets[n]):
                blocked.extend((oy - clearance - dy - h, oy + oh + clearance - dy)
                               for ox, oy, ow, oh in occupied if nx < ox + ow + clearance and nx + w + clearance > ox)
        # Sweep the blocked intervals in either direction to find the nearest clear origin.
        above = below = round(preferred_y, 3)
        for low, high in sorted(blocked, reverse=True):
            if low < above < high:
                above = math.floor(low)
        for low, high in sorted(blocked):
            if low < below < high:
                below = math.ceil(high)
        y = min((above, below), key=lambda value: abs(value - preferred_y))
        if anchor is not None and len(chain) == 1 and chain[0] in input_groups:
            # Snap into the adjacent slot above the reference input when it is already within one grid step.
            adjacent = round(positions[anchor][1] - sizes[chain[0]][1] - clearance, 3)
            if abs(y - adjacent) <= rise and not any(low < adjacent < high for low, high in blocked):
                y = adjacent
        return {n: (nx, y + dy) for n, (nx, dy) in offsets.items()}

    while pending:
        # Place the longest connected run first. Other inputs to that run become adjacent branches.
        chains = {}
        def chain_to(node, visiting):
            if node in chains:
                return chains[node]
            feeders = (n for n in upstream.get(node, ()) if n in pending and n not in visiting)
            chain = [node] + max((chain_to(n, visiting | {n}) for n in feeders), key=len, default=[])
            chains[node] = chain
            return chain
        ends = [(source, output, target, port) for source, output, target, port in edges
                if source in pending and target in placed]
        if not ends:
            # A newly created compound can contain only new nodes, including its output terminal.
            source = next((n for n in reversed(new) if n in pending and
                           not any(s == n and t in pending for s, _, t, _ in edges)), None)
            ends = [(source or next(n for n in new if n in pending), '', None, '')]
        source, output, target, port = max(ends, key=lambda edge: len(chain_to(edge[0], {edge[0]})))
        chain = chains[source]
        anchor = None
        if target is None:
            x, y = 0, 0
        else:
            tx, ty = placed[target]
            pitch = sizes[source][0] + body_gap
            x = tx - pitch
            target_pins = pins[target]
            y = ty + target_pins.get(port, target_pins.get(port.partition('.')[0], 65)) - pins[source].get(output, 65)
            groups = [n for n in original_groups if positions[n][0] < tx] if target not in result else []
            if groups:
                nearest = max(positions[n][0] for n in groups)
                # Slight hand offsets can put several groupings in one column. Prefer its wired reference.
                column = [n for n in groups if nearest - positions[n][0] <= rise]
                anchor = max(column, key=lambda n: (n in upstream.get(target, ()), positions[n][0], n))
                x = min(x, positions[anchor][0]) - (pitch if len(chain) > 1 else 0)
            if len(chain) > 1 or target in result:
                y -= rise
        row = pack(chain, round(x, 3), y, anchor)
        placed.update(row)
        result.update(row)
        pending.difference_update(row)
    return result


def numbered_input_name(commands, graph, stem, reserved=()):
    """New native ports follow the graph's numbering, including ports on other I/O groups."""
    occupied = set(query_list(commands.vnnCompound(graph, '/', listPorts=True))) | set(reserved)
    numbers = [int(m[1]) for name in occupied if (m := re.fullmatch(re.escape(stem) + r'(\d+)', name))]
    index = max(numbers, default=0) + 1
    while commands.objExists(graph + '.' + stem + str(index)):
        index += 1
    return stem + str(index)


def native_element_at(commands, graph, ref):
    """Follow a constant-index get_from_array back to one actual shape on a native mesh/curve array."""
    if ref.get('type_name') != STOCK_USD_NODES['element'] or ref.get('port') != 'value':
        return None
    node = ref['node']
    peers = query_list(commands.vnnNode(graph, node, listConnectedNodes=True, connectedTo='array'))
    if len(peers) != 1 or query_list(commands.vnnNode(graph, node, listConnectedNodes=True, connectedTo='index')):
        return None
    port = root_graph_input(commands, graph, peers[0])
    owner, _, name = peers[0].lstrip('/').partition('.')
    if not port or owner in query_list(commands.vnnCompound(graph, '/', listNodes=True)):
        port = name if graph_input_group_owners(commands, graph).get(name) == owner else None
    if not port or commands.vnnCompound(graph, '/', queryPortDataType=port) != OBJECT_ARRAY:
        return None
    index = commands.vnnNode(graph, node, queryPortDefaultValues='index')
    if not isinstance(index, str) or not index.isdecimal():
        return None
    observed = native_input_provenance(commands, graph, port, OBJECT_ARRAY)
    if observed['state'] == 'observed' and all(b['element_index'] is not None for b in observed['bindings']):
        bindings = sorted(observed['bindings'], key=lambda b: b['element_index'])
        if [b['element_index'] for b in bindings] == list(range(len(bindings))) and int(index) < len(bindings):
            return port, bindings[int(index)]


def native_mesh_provenance(commands, graph, port, port_type):
    """Keep the mesh-only adapter contract separate from curve observations."""
    return native_input_provenance(commands, graph, port, port_type, source_types=('mesh',))


def native_input_provenance(commands, graph, port, port_type, source_types=('mesh', 'nurbsCurve')):
    """Observe exact native bindings without inferring import settings or equivalence."""
    result = {'graph_port': port, 'port_type': port_type, 'state': 'unresolved', 'bindings': []}
    try:
        if port_type not in ('Object', 'array<Object>') or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', port):
            raise ValueError('This is not a proved native Object input boundary.')
        destination_root = graph + '.' + port
        pairs = native_source_names(commands.listConnections(
            destination_root, source=True, destination=False, plugs=True, connections=True,
            fullNodeName=True, skipConversionNodes=False))
        if len(pairs) % 2:
            raise ValueError('The external connection pairs are incomplete.')
        if not pairs:
            result['state'] = 'unconnected'
            return result
        seen, families, destination_forms = set(), set(), set()
        for destination, listed_source in zip(pairs[::2], pairs[1::2]):
            binding = {'destination': destination, 'listed_source': listed_source}
            result['bindings'].append(binding)
            match = re.fullmatch(re.escape(destination_root) + r'\[(0|[1-9][0-9]*)\]', destination)
            if destination == destination_root:
                index = None
            elif match:
                index = int(match.group(1))
            else:
                raise ValueError('An external destination does not match the exact graph input.')
            if destination in seen:
                raise ValueError('Duplicate destination records cannot identify independent bindings.')
            seen.add(destination)
            destination_forms.add('scalar' if index is None else 'indexed')
            source = commands.connectionInfo(destination, sourceFromDestination=True)
            binding.update(element_index=index, source_plug=source)
            if not isinstance(source, str) or not source:
                raise ValueError('An exact incoming source plug is unavailable.')
            node, separator, attribute = source.partition('.')
            if not separator or not node or any(char in node for char in '*?[]\n\r') or attribute not in ('worldMesh[0]', 'worldSpace[0]'):
                raise ValueError('Only proved worldMesh[0] and worldSpace[0] native source forms are recognized here.')
            paths = native_source_names(commands.ls(node, long=True, allPaths=True))
            binding['paths'] = paths
            if len(paths) != 1 or not isinstance(paths[0], str) or not paths[0].startswith('|'):
                raise ValueError('The native shape occurrence is missing, ambiguous or instanced.')
            source_type = commands.nodeType(paths[0])
            binding['node_type'] = source_type
            expected_attribute = {'mesh': 'worldMesh[0]', 'nurbsCurve': 'worldSpace[0]'}.get(source_type)
            if source_type not in source_types or attribute != expected_attribute:
                raise ValueError('The native shape type and exact source attribute do not match a supported binding.')
            families.add(source_type)
            if source_type == 'mesh' and ((port_type == 'Object') != (index is None)):
                raise ValueError('The mesh destination shape does not match its proved native boundary.')
            uuids = native_source_names(commands.ls(paths[0], uuid=True))
            if len(uuids) != 1 or not isinstance(uuids[0], str) or not uuids[0]:
                raise ValueError('The source shape identity is unavailable.')
            listed_node, separator, listed_attribute = listed_source.partition('.')
            if (not separator or not listed_node or any(char in listed_node for char in '*?[]\n\r')
                    or listed_attribute not in (attribute.split('[', 1)[0], attribute)):
                raise ValueError('The enumerated source conflicts with the exact incoming plug.')
            if listed_node != node:
                listed_paths = native_source_names(commands.ls(listed_node, long=True, allPaths=True))
                if listed_paths != paths or native_source_names(commands.ls(listed_paths[0], uuid=True)) != uuids:
                    raise ValueError('The enumerated source identity conflicts with the exact incoming plug.')
            binding.update(path=paths[0], uuid=uuids[0], attribute=attribute,
                           source_plug=paths[0] + '.' + attribute)
        if len(families) != 1 or len(destination_forms) != 1:
            raise ValueError('Mixed native families or scalar/indexed destinations do not establish one import.')
        if families == {'mesh'} and port_type == 'Object' and len(result['bindings']) != 1:
            raise ValueError('A scalar mesh Object input has more than one external binding.')
        if families == {'nurbsCurve'}:
            result.update(source_family='nurbs_curve', sampling_settings='unavailable')
        # Preserve host enumeration and explicit indices; this is not a payload-order claim.
        result['state'] = 'observed'
    except (RuntimeError, ValueError, TypeError, AttributeError) as error:
        result['error'] = str(error)
    return result


def _stored_pathinfo(document, port):
    found = {}

    def walk(node):
        if isinstance(node, dict):
            if node.get('portName') == port:
                for meta in node.get('metadata', ()):
                    if meta.get('metaName') == 'pathinfo':
                        found.update({item['metaName']: item.get('metaValue') for item in meta['metadata']})
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    walk(document)
    return found


def native_stored_settings(commands, graph, port):
    """What an import recorded; connections, not this, say what it reads. Empty without pathinfo."""
    return _stored_pathinfo(json.loads(commands.getAttr(graph + '.saveContainerToJSON')), port)


def native_import_settings(commands, graph, port):
    """The fields an import changed; absent ones take Bifrost's defaults."""
    document = json.loads(commands.getAttr(graph + '.saveContainerToJSON'))
    versions = {item.get('metaValue') for item in document.get('header', {}).get('metadata', ())
                if item.get('metaName') == 'adskFileFormatVersion'}
    if versions != set(GRAPH_JSON_VERSIONS):
        raise ValueError('This graph uses a saved format the connector has not been tested with, '
                         'so its import settings cannot be read safely.')
    return {key: value for key, value in _stored_pathinfo(document, port).items()
            if key not in NATIVE_FIXED_FIELDS and value is not None}


def native_setting_problem(families, key, value):
    """Why a known field cannot hold this value. Bifrost accepts bad values silently, so check here."""
    field = next((item for family in families for item in NATIVE_SETTINGS[family] if item['key'] == key), None)
    if field is None:
        return None  # A field this table does not know is kept as captured, and never offered.
    if 'choices' in field and value not in [choice for choice, _ in field['choices']]:
        return '{} cannot be {!r}.'.format(field['label'], value)
    if field.get('number'):
        try:
            if not 0 < float(value) < float('inf'):
                raise ValueError(value)
        except ValueError:
            return '{} needs a number above zero.'.format(field['label'])
    return None


def native_setting_groups(families, values):
    """The Parameter Editor's groups for these kinds, in its order; a sampling mode shows only the fields it uses."""
    groups = []
    for family in families:
        for field in NATIVE_SETTINGS[family]:
            when = field.get('when')
            if when and values.get(when[0], native_setting_default(when[0])) != when[1]:
                continue
            title = field.get('group', NATIVE_SETTING_TITLES[family])
            if not groups or groups[-1][0] != title:
                groups.append((title, []))
            groups[-1][1].append(field)
    return groups


def native_setting_default(key):
    """One port can hold mesh and curve fields together, measured; each affects only its own kind."""
    return next((item['default'] for fields in NATIVE_SETTINGS.values() for item in fields if item['key'] == key), None)


def native_setting_changes(commands, graph, port, wanted):
    """The stated fields this port does not hold; a preset changes what it states, never more."""
    stored = native_stored_settings(commands, graph, port)
    return {key: value for key, value in wanted.items() if stored.get(key, native_setting_default(key)) != value}


def native_port_options(path, settings=None):
    fields = ''.join(';{}={}'.format(key, value) for key, value in sorted((settings or {}).items()))
    return 'pathinfo={path=' + path + fields + ';setOperation=+;active=true}'


def native_path_value(sources):
    """The space-separated slash form a real drag stores, from source shape plugs."""
    return ' '.join(plug.split('.', 1)[0].replace('|', '/') for plug in sources)


def native_mesh_port_options(port_type, paths, settings=None):
    """Describe exact mesh occurrences; repeats belong to target edges, not path unions."""
    if (port_type not in ('Object', 'array<Object>') or not isinstance(paths, (list, tuple))
            or not paths or (port_type == 'Object' and len(paths) != 1)):
        raise ValueError('Choose one mesh for Object, or a nonempty mesh sequence for array<Object>.')
    if any(not isinstance(path, str) or not path.startswith('|') or not path.strip('|')
           or any(not part for part in path.split('|')[1:])
           or re.search(r'[\s*?\[\]{};=.\\]', path) for path in paths):
        raise ValueError('Native mesh imports require exact full DAG shape paths.')
    if len(set(paths)) != len(paths):
        raise ValueError('Repeated contributions must reuse an input at distinct target positions.')
    return native_port_options(native_path_value(paths), settings)


def native_curve_port_options(port_type, paths, settings=None):
    """Initialize exact curves; scalar Object can contain several sampled strands."""
    if port_type not in ('Object', 'array<Object>'):
        raise ValueError('Native curves require Object or array<Object>.')
    return native_mesh_port_options('array<Object>', paths, settings)


def geometry_chain(item, refs):
    """A connected import captures as one role. An Object import made with several curves binds by element,
    and stays a merged role even when one curve is left."""
    provenance = refs[0].get('provenance', {}) if len(refs) == 1 else {}
    if (item['type'] not in ('Object', OBJECT_ARRAY) or item['mode'] != 'direct' or len(refs) != 1
            or refs[0].get('type', refs[0].get('output_type')) != item['type'] or provenance.get('state') != 'observed'):
        return None
    bindings = provenance['bindings']
    merged = item['type'] == 'Object' and any(binding.get('element_index') is not None for binding in bindings)
    if item['type'] == 'Object' and len(bindings) != 1 and not merged:
        return None
    node_type = bindings[0]['node_type']
    source = {'provider': 'native', 'node_types': [node_type], 'attribute': GEOMETRY_ATTRIBUTES[node_type]}
    if merged:
        source['merge'] = True
    return {'port': item['port'], 'graph_port': refs[0]['port'], 'port_type': item['type'], 'source': source}


def native_import_bindings(request, source_type):
    """Arrays always index; merged curves on one Object index by population."""
    indexed = (request['port_type'] == OBJECT_ARRAY or source_type == 'nurbsCurve' and len(request['sources']) > 1)
    return [(index if indexed else None, source['path'], source['uuid'])
            for index, source in enumerate(request['sources'])]


def inspect_compound_inputs(commands, graph, include_node_inputs=False, include_native_provenance=False, endpoint=None):
    """Read root-compound input boundaries; occurrences stay separate from presets."""
    c, diagnostics = commands, []

    def read(label, function, listing=False):
        try:
            value = function()
            if listing:
                value = query_list(value)
                if any(not isinstance(item, str) or not item for item in value):
                    raise ValueError('Expected port or endpoint names.')
            return value
        except (RuntimeError, ValueError, TypeError) as error:
            diagnostics.append({'detail': '{}: {}'.format(label, error), 'mesh': False})
            return None

    roots = read('Root items', lambda: c.vnnCompound(graph, '/', listNodes=True), True)
    graph_names = read('Graph inputs', lambda: c.vnnCompound(graph, '/', listPorts=True, inputPort=True), True)
    graph_inputs = {name: read('Graph input ' + name, lambda name=name: c.vnnCompound(
        graph, '/', queryPortDataType=name)) for name in graph_names or []}
    root_type = read('Graph identity', lambda: c.vnnNode(graph, '/', queryTypeName=True))
    aliases = {'', graph, graph.lstrip('|'), graph.rsplit('|', 1)[-1]}
    identity_known = isinstance(root_type, str) and len(root_type.split(',')) == 3 and bool(root_type.rsplit(',', 1)[-1])
    if identity_known:
        aliases.add(root_type.rsplit(',', 1)[-1])
    root_names = {name.lstrip('/') for name in roots or []}
    source_types, output_types, io_interfaces, native_inputs = {}, {}, {}, {}

    def native_input(port):
        if port not in native_inputs:
            native_inputs[port] = native_input_provenance(c, graph, port, graph_inputs[port])
        return deepcopy(native_inputs[port])

    def source_reference(raw, target_type):
        path, separator, port = raw.lstrip('/').partition('.')
        result = {'endpoint': raw, 'kind': 'unresolved'}
        if separator and path in aliases and port in graph_inputs and path not in root_names:
            result.update(kind='graph_input', port=port, type=graph_inputs[port])
            if include_native_provenance and graph_inputs[port] in ('Object', 'array<Object>'):
                result['provenance'] = native_input(port)
        elif separator and path in aliases:
            result['kind'] = 'ambiguous'
        elif separator and path in root_names and '/' not in path:
            if path not in source_types:
                source_types[path] = read('Source ' + path, lambda: c.vnnNode(graph, '/' + path, queryTypeName=True))
            result.update(kind='root_node', node='/' + path, port=port, type_name=source_types[path])
            if target_type in ('Object', 'array<Object>') and (include_native_provenance
                    or source_types[path] == '' and port in graph_inputs):
                if include_native_provenance:
                    result['provenance'] = {'state': 'unresolved', 'bindings': [],
                                            'error': 'No verified native geometry input bridge for this root source.'}
                key = (path, port)
                if key not in output_types:
                    output_types[key] = read(raw + ' source type', lambda: c.vnnNode(
                        graph, '/' + path, queryPortDataType=port))
                result['output_type'] = output_types[key]
                if source_types[path] == '' and port in graph_inputs and output_types[key] == graph_inputs[port]:
                    if path not in io_interfaces:
                        io_interfaces[path] = (
                            read(raw + ' I/O inputs', lambda: native_source_names(c.vnnNode(
                                graph, '/' + path, listPorts=True, inputPort=True))),
                            read(raw + ' I/O outputs', lambda: native_source_names(c.vnnNode(
                                graph, '/' + path, listPorts=True, outputPort=True))))
                    inputs, outputs = io_interfaces[path]
                    if inputs == [] and outputs is not None and port in outputs:
                        if include_node_inputs:
                            result['input_group_port'] = True
                        if include_native_provenance:
                            result['provenance'] = native_input(port)
        return result

    def contribution(compound, port):
        endpoint = compound + '.' + port
        peers = read(endpoint + ' incoming wires', lambda: c.vnnNode(
            graph, compound, listConnectedNodes=True, connectedTo=port), True)
        data_type = read(endpoint + ' type', lambda: c.vnnNode(graph, compound, queryPortDataType=port))
        return {'endpoint': endpoint, 'type': data_type,
                'sources': [source_reference(peer, data_type) for peer in peers] if peers is not None else None}

    compounds, boundaries = [], []
    for name in roots or []:
        compound = '/' + name.lstrip('/')
        if compound.count('/') != 1 or endpoint is not None and compound != endpoint[0]:
            continue
        try:
            kind = c.vnnCompound(graph, compound, specializedTypeName=True)
        except RuntimeError as error:
            kind = 'native_node' if _not_compound_error(error, compound) else None
        eligible = kind in ('Compound', 'AminoVnn_Compound', 'native_node')
        if not eligible and not include_node_inputs:
            continue
        before = len(diagnostics)
        identity = read(compound + ' type', lambda: c.vnnNode(graph, compound, queryTypeName=True))
        if (not eligible or kind == 'native_node') and not identity:
            if len(diagnostics) != before:
                boundaries.append({'compound': compound, 'inputs': [], 'inputs_known': False})
            continue  # I/O terminals have no node type; do not inventory graph outputs.
        ports = read(compound + ' inputs', lambda: c.vnnNode(graph, compound, listPorts=True, inputPort=True), True)
        target = {'compound': compound, 'inputs': [], 'inputs_known': ports is not None,
                  'referenced': read(compound + ' reference', lambda: input_target_reference(c, graph, compound)) if eligible else None,
                  'type_name': identity}
        if kind == 'native_node' and value_node_type(identity):
            target['value_node'] = True
        boundaries.append(target)
        if eligible:
            compounds.append(target)
        for port in ports or []:
            if endpoint is not None and endpoint[1] is not None and port != endpoint[1]:
                continue
            parent = contribution(compound, port)
            data_type = parent['type']
            children = []
            if not isinstance(data_type, str) or data_type.startswith('array<'):
                children = read(parent['endpoint'] + ' children', lambda: c.vnnNode(
                    graph, compound, listPortChildren=port), True)
            # String-array literal defaults expose numeric children even while a
            # whole array is connected. They are values, never fan-in wire slots.
            if data_type == 'array<string>' and children and children == [str(i) for i in range(len(children))]:
                literal_values, literal_children = [], True
                for child in children:
                    child_port = port + '.' + child
                    item = contribution(compound, child_port)
                    nested = read(item['endpoint'] + ' children', lambda child_port=child_port:
                                  c.vnnNode(graph, compound, listPortChildren=child_port), True)
                    value = read(item['endpoint'] + ' default', lambda child_port=child_port:
                                 c.vnnNode(graph, compound, queryPortDefaultValues=child_port))
                    literal_children &= item['type'] == 'string' and item['sources'] == [] and nested == [] and isinstance(value, str)
                    literal_values.append(value)
                default = read(parent['endpoint'] + ' default', lambda: c.vnnNode(
                    graph, compound, queryPortDefaultValues=port))
                if literal_children and (default == literal_values or len(literal_values) == 1 and default == literal_values[0]):
                    children = []
            occurrences, child_error = [], False
            for raw in children or []:
                child = raw
                for prefix in (compound + '.' + port + '.', compound.lstrip('/') + '.' + port + '.', port + '.'):
                    if child.startswith(prefix):
                        child = child[len(prefix):]
                        break
                if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', child):
                    diagnostics.append({'detail': '{}: unrecognized child address {!r}'.format(parent['endpoint'], raw), 'mesh': False})
                    child_error = True
                    continue
                occurrences.append(contribution(compound, port + '.' + child))
            if children and len({item['endpoint'] for item in occurrences}) != len(occurrences):
                child_error = True
                diagnostics.append({'detail': parent['endpoint'] + ': duplicate child addresses', 'mesh': False})
            if parent['sources']:
                occurrences.insert(0, parent)
            known = (parent['sources'] is not None and children is not None and not child_error
                     and all(item['sources'] is not None for item in occurrences))
            mode = ('unknown' if not known else 'ambiguous' if children and parent['sources'] else
                    'fanin' if children else 'direct' if parent['sources'] else 'empty')
            if any(item['sources'] is not None and len(item['sources']) > 1 for item in occurrences):
                mode = 'ambiguous'
            item = {'port': port, 'endpoint': parent['endpoint'], 'type': data_type,
                    'mode': mode, 'connections_known': known, 'contributions': occurrences}
            if mode != 'fanin' and data_type == OBJECT_ARRAY and children and not child_error and parent['sources'] == []:
                item['slot_inventory_known'] = True
            target['inputs'].append(item)
    return {'graph': graph, 'graph_inputs': graph_inputs, 'graph_inputs_known': graph_names is not None,
            'root_identity_known': identity_known, 'compounds': compounds, 'boundaries': boundaries,
            'compounds_known': roots is not None, 'diagnostics': diagnostics}


def geometry_builder_parts(commands, graph, builder, *, capture=False):
    inventory = inspect_compound_inputs(commands, graph, include_node_inputs=True,
                                        include_native_provenance=capture, endpoint=(builder, None))
    surface = next((entry for entry in inventory['boundaries'] if entry['compound'] == builder), None)
    if not surface or not surface['inputs_known'] or any(
            port['type'] != 'Object' or port['mode'] != 'direct' for port in surface['inputs']):
        raise ValueError('The geometry builder contains a whole array or an unrecognized contribution.')
    return [entry['contributions'][0] for entry in surface['inputs']]


def compound_graph_consumers(inspection):
    """Recover hidden fan-in consumers before deciding whether an exposure is shared."""
    if not inspection['graph_inputs_known'] or not inspection['compounds_known'] or not inspection['root_identity_known']:
        raise ValueError('Cannot verify graph-input consumers; refresh after the input queries succeed.')
    result = {port: set() for port in inspection['graph_inputs']}
    for target in inspection['boundaries']:
        if not target['inputs_known']:
            raise ValueError('Cannot inspect compound inputs: ' + target['compound'])
        for item in target['inputs']:
            if not item['connections_known']:
                raise ValueError('Cannot verify incoming connections: ' + item['endpoint'])
            for occurrence in item['contributions']:
                for source in occurrence['sources']:
                    if source['kind'] == 'ambiguous':
                        raise ValueError('Cannot identify the input source at {}: {}'.format(
                            occurrence['endpoint'], source['endpoint']))
                    if source['kind'] == 'graph_input' or source.get('input_group_port'):
                        result[source['port']].add(occurrence['endpoint'])
    return result


def inspect_graph_inputs(commands, graph, include_native_provenance=False):
    """Inspect the graph input boundary without requiring or entering a consumer."""
    c, diagnostics, inputs, known, identity = commands, [], [], False, None
    try:
        names = native_source_names(c.vnnCompound(graph, '/', listPorts=True, inputPort=True))
        if len(set(names)) != len(names):
            raise ValueError('The graph input inventory contains duplicates.')
        identity = c.vnnNode(graph, '/', queryTypeName=True)
        for name in names:
            if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', name):
                raise ValueError('The graph input inventory contains an invalid port name.')
            data_type = c.vnnCompound(graph, '/', queryPortDataType=name)
            ref = {'endpoint': '.' + name, 'kind': 'graph_input', 'port': name, 'type': data_type}
            if include_native_provenance and data_type in OBJECT_TYPES:
                ref['provenance'] = native_input_provenance(c, graph, name, data_type)
            inputs.append({'port': name, 'endpoint': '/.' + name, 'type': data_type,
                           'mode': 'direct', 'connections_known': True,
                           'contributions': [{'endpoint': '/.' + name, 'type': data_type, 'sources': [ref]}]})
        known = True
    except (RuntimeError, ValueError, TypeError) as error:
        diagnostics.append({'detail': 'Graph inputs: ' + str(error), 'mesh': False})
    identity_known = isinstance(identity, str) and len(identity.split(',')) == 3 and bool(identity.rsplit(',', 1)[-1])
    target = {'kind': 'graph', 'compound': '/', 'inputs': inputs, 'inputs_known': known,
              'referenced': False, 'type_name': identity}
    return {'graph': graph, 'graph_inputs': {item['port']: item['type'] for item in inputs},
            'graph_inputs_known': known, 'root_identity_known': identity_known,
            'compounds': [target], 'boundaries': [], 'compounds_known': True, 'diagnostics': diagnostics}


def matrix_array_bindings(commands, graph, port):
    """Read every materialized element; sparse/literal/whole-array inputs are not recipes."""
    root = graph + '.' + port
    indices = commands.getAttr(root, multiIndices=True)
    indices = [] if indices is None else indices
    if (not isinstance(indices, (list, tuple)) or any(type(index) is not int for index in indices)
            or sorted(indices) != list(range(len(indices)))):
        raise ValueError('Value array must use dense indexed connections: ' + root)
    pairs = native_source_names(commands.listConnections(root, source=True, destination=False, plugs=True,
        connections=True, fullNodeName=True, skipConversionNodes=False))
    destinations = [root + '[{}]'.format(index) for index in range(len(indices))]
    if len(pairs) != 2 * len(destinations) or set(pairs[::2]) != set(destinations):
        raise ValueError('Value array contains a literal, sparse or whole-array source: ' + root)
    sources = tuple(commands.connectionInfo(destination, sourceFromDestination=True) for destination in destinations)
    if any(not source or not commands.isConnected(source, destination)
           for source, destination in zip(sources, destinations)):
        raise ValueError('Cannot resolve every value-array source: ' + root)
    return sources


def compatible_value_type(maya_type, expected):
    if expected in ('Math::float4x4', 'Math::double4x4'):
        return maya_type in ('matrix', 'fltMatrix')
    if expected.startswith(('Math::float', 'Math::double')):
        return maya_type in ('float' + expected[-1], 'double' + expected[-1])
    if expected == 'string':
        return maya_type == 'string'
    return maya_type in {'bool', 'byte', 'char', 'short', 'long', 'long long int', 'enum',
                         'float', 'double', 'doubleAngle', 'doubleLinear', 'time'}


def output_signature(commands, graph, node, port):
    """Read the immediate producer interface; never open its algorithm."""
    roots = native_source_names(commands.vnnCompound(graph, '/', listNodes=True))
    if node.lstrip('/') not in {name.lstrip('/') for name in roots}:
        raise ValueError('The selected Bifrost producer no longer exists.')
    outputs = native_source_names(commands.vnnNode(graph, node, listPorts=True, outputPort=True))
    inputs = native_source_names(commands.vnnNode(graph, node, listPorts=True, inputPort=True))
    if port not in outputs or port in inputs:
        raise ValueError('The selected Bifrost endpoint is not an output.')
    return {'type_name': commands.vnnNode(graph, node, queryTypeName=True),
            'type': commands.vnnNode(graph, node, queryPortDataType=port),
            'inputs': tuple((name, commands.vnnNode(graph, node, queryPortDataType=name),
                             tuple(native_source_names(commands.vnnNode(graph, node, listConnectedNodes=True,
                                                                        connectedTo=name)))) for name in inputs),
            'outputs': tuple((name, commands.vnnNode(graph, node, queryPortDataType=name)) for name in outputs)}


def value_array_route(commands, graph, item):
    """Resolve ordered external inputs or one existing typed producer output."""
    element = array_element_type(item['type'])
    if not element or not item['connections_known'] or item['mode'] in ('unknown', 'ambiguous'):
        raise ValueError('The value-array input route is unresolved.')
    if item['mode'] == 'empty':
        return []
    result = []
    for occurrence in item['contributions']:
        refs = occurrence['sources']
        if (occurrence['type'] not in (element, item['type']) or len(refs) != 1):
            raise ValueError('Each array contribution needs one compatible source.')
        ref = refs[0]
        if ref['kind'] == 'graph_input' and ref['type'] == occurrence['type']:
            root = graph + '.' + ref['port']
            parent_source = commands.connectionInfo(root, sourceFromDestination=True)
            if occurrence['type'] == element or parent_source:
                result.append(root)
            else:
                values = matrix_array_bindings(commands, graph, ref['port'])
                result.extend(root + '[{}]'.format(index) for index in range(len(values)))
        elif ref['kind'] == 'root_node':
            # A build_array of matrices is captured element by element; any other producer is captured as one output.
            if (item['type'] == MATRIX_ARRAY and ref['type_name'] == 'BifrostGraph,Core::Array,build_array'
                    and ref['port'] == 'array' and item['mode'] == 'direct'):
                destinations = matrix_route(commands, graph, item)
                if destinations:
                    return destinations
            signature = output_signature(commands, graph, ref['node'], ref['port'])
            if signature['type'] != occurrence['type']:
                raise ValueError('The producer output type does not match the array contribution.')
            result.append(output_choice(graph, ref['node'], ref['port']))
        else:
            raise ValueError('The array contribution has no supported direct source.')
    return result


def matrix_route(commands, graph, item):
    """Resolve only proved root-interface forms, never arbitrary upstream algorithms."""
    if item['type'] != MATRIX_ARRAY or not item['connections_known'] or item['mode'] in ('unknown', 'ambiguous'):
        raise ValueError('The matrix-array input route is unresolved.')
    if item['mode'] == 'empty':
        return []
    if item['mode'] == 'fanin':
        result = []
        for occurrence in item['contributions']:
            refs = occurrence['sources']
            if (occurrence['type'] not in ('Math::float4x4', MATRIX_ARRAY) or len(refs) != 1
                    or refs[0]['kind'] != 'graph_input' or refs[0]['type'] != occurrence['type']):
                raise ValueError('Each matrix contribution needs a direct matrix or matrix-array graph input.')
            root = graph + '.' + refs[0]['port']
            if occurrence['type'] == MATRIX_ARRAY:
                values = matrix_array_bindings(commands, graph, refs[0]['port'])
                result.extend(root + '[{}]'.format(index) for index in range(len(values)))
            else:
                result.append(root)
        return result
    refs = item['contributions'][0]['sources']
    if len(refs) != 1:
        raise ValueError('Expected one whole matrix-array source.')
    ref = refs[0]
    if ref['kind'] == 'graph_input' and ref['type'] == MATRIX_ARRAY:
        values = matrix_array_bindings(commands, graph, ref['port'])
        return [graph + '.' + ref['port'] + '[{}]'.format(index) for index in range(len(values))]
    if (ref['kind'] != 'root_node' or ref['type_name'] != 'BifrostGraph,Core::Array,build_array'
            or ref['port'] != 'array'):
        raise ValueError('This matrix-array producer has no supported portable source recipe.')
    node = ref['node']
    if commands.vnnNode(graph, node, queryPortDataType='array') != MATRIX_ARRAY:
        raise ValueError('The matrix array builder has an unrecognized surface interface.')
    # The shared inspector inventories only root interfaces, including built-ins; only the builder is needed here.
    inspection = inspect_compound_inputs(commands, graph, include_node_inputs=True, endpoint=(node, None))
    boundary = next((entry for entry in inspection['boundaries'] if entry['compound'] == node), None)
    if not boundary or not boundary['inputs_known']:
        raise ValueError('Cannot inspect the matrix array builder inputs.')
    result = []
    for child in boundary['inputs']:
        refs = [source for occurrence in child['contributions'] for source in occurrence['sources'] or []]
        if (not child['connections_known'] or child['mode'] != 'direct' or child['type'] != 'Math::float4x4'
                or len(refs) != 1 or refs[0]['kind'] != 'graph_input' or refs[0]['type'] != 'Math::float4x4'):
            raise ValueError('Only direct scalar contributions to a matrix array builder can be captured.')
        result.append(graph + '.' + refs[0]['port'])
    return result



def graph_input_group_owners(commands, graph):
    """Resolve each exposed graph input to a uniquely observed root I/O group."""
    try:
        ports = set(native_source_names(commands.vnnCompound(graph, '/', listPorts=True, inputPort=True)))
        roots = native_source_names(commands.vnnCompound(graph, '/', listNodes=True))
    except (RuntimeError, TypeError, ValueError):
        return {}
    owners, ambiguous = {}, set()
    for node in dict.fromkeys(root.lstrip('/') for root in roots):
        if not node or '/' in node or '.' in node:
            continue
        try:
            if (commands.vnnNode(graph, '/' + node, queryTypeName=True) != ''
                    or native_source_names(commands.vnnNode(graph, '/' + node, listPorts=True, inputPort=True))):
                continue
            outputs = native_source_names(commands.vnnNode(graph, '/' + node, listPorts=True, outputPort=True))
        except (RuntimeError, TypeError, ValueError):
            continue
        if len(set(outputs)) != len(outputs) or not set(outputs) <= ports:
            continue
        for port in outputs:
            if port in owners:
                ambiguous.add(port)
            owners[port] = node
    return {port: node for port, node in owners.items() if port not in ambiguous}


def authored_input_order(commands, graph, compound, ports):
    """Apply the graph editor's authored NodeLayout order to the observed surface rows."""
    if compound == '/':
        return list(ports)
    try:
        values = native_source_names(commands.vnnNode(graph, compound, queryMetaData='UILayout'))
        if len(values) != 1:
            return list(ports)
        layout = json.loads(values[0])['NodeLayout']['items']
    except (RuntimeError, ValueError, TypeError, KeyError, RecursionError):
        return list(ports)
    if not isinstance(layout, list):
        return list(ports)
    order, pending = {}, list(reversed(layout))
    while pending:
        item = pending.pop()
        if not isinstance(item, dict):
            continue
        name, children = item.get('port'), item.get('items')
        if isinstance(name, str):
            order.setdefault(name, len(order))
        if isinstance(children, list):
            pending.extend(reversed(children))
    return sorted(ports, key=lambda port: order.get(port, order.get(port.partition('.')[0], len(order))))


class MappingCapture:
    """Inspect logical compound inputs, then extract supported portable value recipes."""

    def __init__(self, commands=cmds):
        self.commands = commands
        self.last_inspection = None

    def display_inputs(self, graph, drafts):
        """Presentation facts for one drop; never rewrite a draft's capture observations."""
        owners = graph_input_group_owners(self.commands, graph)
        entries = {}
        for draft in drafts:
            compound = draft.target['compound']
            if compound in entries:
                continue  # Alternate captures of one compound see the same surface.
            exposures = {}
            for row in draft.rows:
                item = row['input']
                labels = []
                for contribution in item.get('contributions', ()):
                    for ref in contribution['sources'] or ():
                        port = ref.get('port')
                        if not port:
                            continue
                        owner = owners.get(port)
                        if ref['kind'] != 'graph_input':
                            is_group = ref['kind'] == 'root_node' and ref.get('type_name') == ''
                            witnessed = ref.get('input_group_port') or ref.get('provenance', {}).get('state') == 'observed'
                            matches = ref.get('node') == '/' + owner if owner else witnessed
                            if not (is_group and matches):
                                continue
                        labels.append(owner + '.' + port if owner else port)
                exposures[item['port']] = tuple(labels)
            entries[compound] = {'order': authored_input_order(self.commands, graph, compound, exposures),
                                 'exposures': exposures}
        return entries

    def graph(self, name):
        if not name or any(char in name for char in '*?[]\n\r'):
            raise ValueError('Drop one exact Bifrost graph or its transform.')
        nodes = self.commands.ls(name, long=True) or []
        if len(nodes) != 1:
            raise ValueError('The dropped name does not identify one graph.')
        node = nodes[0]
        if self.commands.nodeType(node) in GRAPH_TYPES:
            return node
        shapes = self.commands.listRelatives(node, shapes=True, fullPath=True) or []
        graphs = [shape for shape in shapes if self.commands.nodeType(shape) in GRAPH_TYPES]
        if len(graphs) != 1:
            raise ValueError('Drop an object containing exactly one Bifrost graph.')
        return graphs[0]

    def source(self, destination, collection=False):
        from maya.api import OpenMaya as om
        selection = om.MSelectionList()
        selection.add(destination)
        incoming = selection.getPlug(0).connectedTo(True, False)
        if not incoming:
            return None
        if len(incoming) != 1:
            raise ValueError('Multiple incoming source plugs are unsupported.')
        plug = incoming[0]
        attr = om.MFnAttribute(plug.attribute())
        if not attr.readable:
            raise ValueError('Use a readable value attribute.')
        is_dag = plug.node().hasFn(om.MFn.kDagNode)
        paths = list(om.MDagPath.getAllPathsTo(plug.node())) if is_dag else []
        if plug.isElement:
            if not is_dag or not attr.worldSpace:
                raise ValueError('Only world-space DAG instance array elements are supported.')
            paths = [path for path in paths if path.instanceNumber() == plug.logicalIndex()]
        if is_dag and len(paths) != 1:
            raise ValueError('The source plug does not identify one DAG instance.')
        node = paths[0].fullPathName() if is_dag else om.MFnDependencyNode(plug.node()).name()
        attribute = plug.partialName(includeNodeName=False, includeNonMandatoryIndices=True,
                                     includeInstancedIndices=True, useAlias=False,
                                     useFullAttributePath=True, useLongNames=True)
        # Child elements of arrays need a separate array policy; do not flatten them.
        if '[' in attribute and not plug.isElement:
            raise ValueError('Nested array attributes are not supported.')
        node_type = self.commands.nodeType(node)
        if node_type == 'network' and attribute in RENDER_FIELDS and node in render_settings_nodes(self.commands, node):
            render_settings_snapshot(self.commands, node)
            return {'object': node, 'attribute': attribute, 'provider': 'maya', 'render_binding': node,
                    'node_types': ['network'], 'contribution': 'scalar', 'value_source': True}
        if plug.isArray:
            expected = 'array<{}>'.format('Math::float4x4' if collection is True else collection)
            if (not collection or node_type not in GRAPH_TYPES
                    or attribute not in native_source_names(self.commands.vnnCompound(node, '/', listPorts=True, outputPort=True))
                    or self.commands.vnnCompound(node, '/', queryPortDataType=attribute) != expected):
                raise ValueError('This whole-array source needs a verified compatible Bifrost output.')
            return {'object': node, 'attribute': attribute, 'provider': 'maya',
                    'node_types': [node_type], 'contribution': 'array'}
        if collection:
            expected = 'Math::float4x4' if collection is True else collection
            if not compatible_value_type(self.commands.getAttr(node + '.' + attribute, type=True), expected):
                raise ValueError('Each collection occurrence must supply ' + expected + '.')
            # Instance indices are resolved from each chosen path, not frozen from the example.
            if plug.isElement:
                attribute = re.sub(r'\[\d+\]', '[0]', attribute)
            return {'object': node, 'attribute': attribute, 'provider': 'maya',
                    'node_types': [node_type], 'contribution': 'scalar'}
        if not is_dag or node_type in GRAPH_TYPES:
            return {'object': node, 'attribute': attribute, 'provider': 'maya',
                    'node_types': [node_type], 'contribution': 'scalar', 'value_source': True}
        is_transform = plug.node().hasFn(om.MFn.kTransform)
        transform = node if is_transform else node.rsplit('|', 1)[0]
        shapes = self.commands.listRelatives(transform, shapes=True, noIntermediate=True, fullPath=True) or []
        if not is_transform:
            if len(shapes) != 1 or shapes[0] != node:
                raise ValueError('The source object needs one unambiguous non-intermediate shape.')
        part = 'transform' if is_transform else 'shape'
        nodes = {part: self.commands.nodeType(node)}
        if is_transform and len(shapes) == 1:
            nodes['shape'] = self.commands.nodeType(shapes[0])
        return {'object': transform, 'nodes': nodes, 'part': part, 'attribute': attribute}

    def typed_chain(self, graph, item, refs):
        """A direct wire from another node or graph, for a type the connector cannot read."""
        if item['mode'] != 'direct' or len(refs) != 1 or not typed_port(item['type']):
            return None
        ref, source, port = refs[0], None, item['port']
        if ref['kind'] == 'root_node' and ref.get('type_name'):
            source = self.output_source(graph, ref['node'], ref['port'], item['type'])
        elif ref['kind'] == 'graph_input' and ref['type'] == item['type'] and item['type'] != OBJECT_ARRAY:
            # A recognized native import or an empty input is not another graph's output.
            if ref.get('provenance', {}).get('state') in ('observed', 'unconnected'):
                return None
            try:
                source, port = self.source(graph + '.' + ref['port']), ref['port']
            except (RuntimeError, ValueError):
                return None  # This only asks whether the wire is Typed; the row keeps its own reason.
            if not source or not set(source.get('node_types', ())) <= set(GRAPH_TYPES) or 'value_source' not in source:
                return None
            if self.commands.vnnCompound(source['object'], '/', queryPortDataType=source['attribute']) != item['type']:
                raise ValueError('The source graph output no longer has the input type: ' + source['attribute'])
        return source and {'port': item['port'], 'graph_port': port, 'port_type': item['type'], 'source': source}

    def output_source(self, graph, node, port, expected):
        signature = output_signature(self.commands, graph, node, port)
        if signature['type'] != expected:
            raise ValueError('The existing output does not have the required type: ' + node + '.' + port)
        if not isinstance(signature['type_name'], str) or not signature['type_name'].strip():
            raise ValueError('The existing output definition is unavailable.')
        referenced = input_target_reference(self.commands, graph, node)
        if self.commands.vnnNode(graph, node, queryTypeName=True) != signature['type_name']:
            raise ValueError('The existing output definition changed during capture.')
        return {'provider': 'bifrost', 'attribute': port, 'node_types': [],
                'output_type_name': signature['type_name'] if referenced else None,
                'contribution': 'array' if array_element_type(expected) else 'scalar'}

    def usd_pair_rows(self, graph, inspection, target, rows, document=None, reference_cache=None):
        """Capture paths witnessed at USD consumers. One Stage can serve several independent paths."""
        by_port = {row['input']['port']: row for row in rows}
        inputs = {port: row['input']['type'] for port, row in by_port.items()}
        routes = discover_usd_inputs(self.commands, graph, target['compound'], inputs, document, reference_cache)
        stage_paths = {}
        consumers = {}
        for route in routes:
            consumers.setdefault(route['stage'], []).append(route['prim'])
        for route in routes:
            stage, prim = route['stage'], route['prim']
            stage_row, prim_row = by_port[stage], by_port[prim]
            facts = dict(stage=stage, prim=prim, file='', path='', prim_type=None,
                         schema_hint=route['schema'], conflict=route['conflict'], optional=route['optional'],
                         related_inputs=route.get('related_inputs', ()), stage_paths=consumers[stage])
            try:
                problem = self.usd_pair_problem(graph, inspection, target, stage_row, prim_row, facts)
            except (RuntimeError, ValueError, TypeError) as error:
                problem = str(error)
            if facts.get('internal_only'):
                continue
            if facts.get('path') and not facts['conflict'] and not problem:
                example = facts['prim_type']
                if facts['schema_hint'] and example != facts['schema_hint']:
                    facts['conflict'] = True
                    facts['schema_hint'] = None
                else:
                    facts['schema_hint'] = example or None
            facts.update(problem=problem, declare_type=not problem)
            if route.get('time'):
                facts['sample_port'] = route['time']
                by_port[route['time']].setdefault('sample_paths', []).append(prim)
            prim_row.pop('missing_source', None)
            prim_row.update(status='incomplete' if problem else 'complete', detail=problem or 'USD prim path captured.',
                            chain=None, usd=dict(facts, half='prim'))
            stage_paths.setdefault(stage, []).append(prim_row['usd'])
        for stage, paths in stage_paths.items():
            row = by_port[stage]
            ready = next((facts for facts in paths if not facts['problem']), paths[0])
            row.pop('missing_source', None)
            row.update(status='incomplete' if ready['problem'] else 'complete',
                       detail=ready['problem'] or 'USD Stage captured.', chain=None, usd=dict(ready, half='stage'))
            if len(paths) > 1:
                row['shared_prims'] = [facts['prim'] for facts in paths]
                for facts in paths:
                    by_port[facts['prim']]['shared_stage'] = True
        if stage_paths:
            self.add_maya_prim_type_hints(rows)

    def add_maya_prim_type_hints(self, rows):
        """MayaUSD's type for an explicitly mapped shape can be an editable default for its paired reader."""
        try:
            from mayaUsd.lib import Adaptor
        except ImportError:
            return
        hints = {}
        for row in rows:
            source = (row['chain'] or {}).get('source', {})
            if source.get('part') != 'shape' or not source.get('object'):
                continue
            obj = source['object']
            if obj not in hints:
                try:
                    shapes = self.commands.listRelatives(obj, shapes=True, noIntermediate=True, fullPath=True) or []
                    hints[obj] = Adaptor(shapes[0]).GetUsdTypeName() if len(shapes) == 1 else None
                except (RuntimeError, TypeError, ValueError):
                    hints[obj] = None
            row['prim_type_hint'] = hints[obj]

    def usd_pair_problem(self, graph, inspection, target, stage_row, prim_row, facts):
        """What keeps one USD pair from being complete, in the author's terms; None when complete."""
        if not all(row['input']['connections_known'] for row in (stage_row, prim_row)):
            return 'The USD Stage or prim-path wiring could not be read.'
        item = prim_row['input']
        prim_refs = [ref for part in item['contributions'] for ref in part['sources'] or []]
        path = None
        if item['mode'] == 'empty' and not prim_refs:
            path = self.commands.vnnNode(graph, target['compound'], queryPortDefaultValues=facts['prim'])
        elif (item['mode'] == 'direct' and len(prim_refs) == 1 and prim_refs[0]['kind'] == 'graph_input'
              and prim_refs[0].get('type') == 'string'
              and prim_row.get('missing_source')):
            plug = graph + '.' + prim_refs[0]['port']
            if not self.commands.connectionInfo(plug, sourceFromDestination=True):
                path = self.commands.getAttr(plug)
        refs = [ref for part in stage_row['input']['contributions'] for ref in part['sources'] or []]
        opener = None
        if (stage_row['input']['mode'] == 'direct' and len(refs) == 1 and refs[0]['kind'] == 'root_node'
                and refs[0].get('type_name') == STOCK_USD_NODES['stage'] and refs[0].get('port') == 'stage'):
            opener = refs[0]['node']
            filename = self.example_filename(graph, inspection, opener)
            if filename:
                facts['opener'] = opener
            if usd_opener_read_only(self.commands, graph, opener) is False:
                facts['read_only'] = False
        if path is None:
            facts['internal_only'] = bool(feeding_node(stage_row) and feeding_node(prim_row))
            driver = feeding_node(prim_row)
            if not driver and len(prim_refs) == 1 and prim_refs[0]['kind'] == 'graph_input':
                plug = graph + '.' + prim_refs[0]['port']
                driver = self.commands.connectionInfo(plug, sourceFromDestination=True) or plug
            return (f"{facts['prim']} is driven by {driver}. Edit its source to change the prim path."
                    if driver else 'The prim-path input has no editable value.')
        if stage_row['input']['mode'] == 'empty' and not refs:
            if path == '':
                return None
            if isinstance(path, str) and path.startswith('/') and all(part.isidentifier() for part in path[1:].split('/')):
                facts['retained_path'] = path
                return None
        if not opener:
            if refs:
                facts['internal_only'] = bool(feeding_node(stage_row) and feeding_node(prim_row))
                return ('{} has an existing Stage connection. Edit it in Bifrost. To demonstrate a saved-file role, '
                        'use an example with open_usd_stage.').format(facts['stage'])
            return "Wire open_usd_stage's stage output into {}.".format(facts['stage'])
        facts['file'] = filename or ''
        if not facts['file']:
            if filename == '' and path == '':
                facts['declare_type'] = True
                return None
            return 'Set the example stage file on open_usd_stage.'
        if not os.path.isabs(facts['file']) or not os.path.isfile(facts['file']):
            return 'The example stage file is missing: ' + facts['file']
        facts['path'] = path if isinstance(path, str) else ''
        if not facts['path']:
            return None  # The reader establishes the mapping even before the artist chooses a prim.
        try:
            facts['prim_type'] = read_usd_prim_type(facts['file'], facts['path'])
        except ValueError as error:
            return str(error)
        return None

    def example_filename(self, graph, inspection, node):
        """Read the opener filename. An empty string identifies an editable empty input; unknown routes return None."""
        c = self.commands
        peers = query_list(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo='file'))
        if not peers:
            value = c.vnnNode(graph, node, queryPortDefaultValues='file')
        else:
            name = root_graph_input(c, graph, peers[0], inspection['graph_inputs']) if len(peers) == 1 else None
            if not name or c.vnnCompound(graph, '/', queryPortDataType=name) != 'string':
                return None
            plug = graph + '.' + name
            value = c.getAttr(plug)
            if value == '' and c.connectionInfo(plug, sourceFromDestination=True):
                return None
        return value if isinstance(value, str) else None

    def inspect(self, name):
        self.last_inspection = None
        result = inspect_compound_inputs(self.commands, self.graph(name), include_native_provenance=True)
        self.last_inspection = result
        return result

    def geometry_elements_chain(self, graph, item):
        """A witnessed fan-in of compatible single shapes defines one portable parent mapping."""
        if item['type'] != OBJECT_ARRAY or item['mode'] not in ('fanin', 'direct'):
            return None
        parts = item['contributions']
        if item['mode'] == 'direct':
            ref, = parts[0]['sources']
            if ref.get('type_name') != 'BifrostGraph,Core::Array,build_array' or ref['port'] != 'array':
                return None
            parts = geometry_builder_parts(self.commands, graph, ref['node'], capture=True)
        observer = None
        settings, family = None, None
        for part in parts:
            refs = part['sources']
            if part['type'] != 'Object' or not refs or len(refs) != 1:
                return None
            chain = geometry_chain(dict(part, mode='direct', port=item['port']), refs)
            if chain and not chain['source'].get('merge'):
                observed = native_import_settings(self.commands, graph, chain['graph_port'])
                if settings is not None and settings != observed:
                    return None
                settings = observed
                kind = chain['source']['node_types'][0]
            elif refs[0].get('type_name') == STOCK_USD_NODES['element']:
                indexed = native_element_at(self.commands, graph, refs[0])
                if indexed:
                    observed = native_import_settings(self.commands, graph, indexed[0])
                    kind = indexed[1]['node_type']
                    if settings is not None and settings != observed or family and family != kind:
                        return None
                    settings, family = observed, kind
                    continue
                node, port = part['endpoint'].split('.', 1)
                route = stock_usd_route(self.commands, graph, node, port, allow_shared_element=True)
                if not route:
                    return None
                if observer is None:
                    observer = ConnectionScene(self.commands)
                facts = observer.stock_usd_facts(route['file'])
                check = stock_usd_selection(facts, route['prim'], 'Object')
                if check['animated'] != bool(route['time']):
                    return None
                kind = 'mesh'
            else:
                return None
            if family and family != kind:
                return None
            family = kind
        if not family:
            return None
        return {'port': item['port'], 'port_type': OBJECT_ARRAY,
                'graph_port': item['port'],
                'source': {'provider': 'native', 'node_types': [family], 'attribute': GEOMETRY_ATTRIBUTES[family],
                           'settings': settings or {}, 'element_layout': 'fanin' if item['mode'] == 'fanin' else 'array'}}

    def named_mesh_slot_rows(self, graph, item):
        """Split a proved Object-array fan-in into independently selectable named child rows."""
        if item['type'] != OBJECT_ARRAY or not (item['mode'] == 'fanin' or item.get('slot_inventory_known')):
            return []
        rows, found = [], False
        for index, occurrence in enumerate(item['contributions']):
            refs = occurrence['sources']
            port = occurrence['endpoint'].split('.', 1)[1]
            child = port.rsplit('.', 1)[1]
            mode = 'unknown' if refs is None else 'ambiguous' if len(refs) > 1 else 'direct' if refs else 'empty'
            slot = {'port': port, 'endpoint': occurrence['endpoint'], 'type': occurrence['type'],
                    'mode': mode, 'connections_known': refs is not None, 'contributions': [occurrence]}
            reason = next((ref['provenance']['error'] for ref in refs or [] if ref.get('provenance', {}).get('error')), None)
            row = {'input': slot, 'status': 'unrecognized', 'chain': None,
                   'detail': reason or 'Define Mapping cannot record child slot “{}” on this {} input.'.format(
                       child, item['type'])}
            rows.append(row)
            if (occurrence['type'] == 'Object' and refs and len(refs) == 1
                    and refs[0].get('provenance', {}).get('state') == 'unconnected'):
                row.update(missing_source=True, detail='The graph input has no external source connection.')
            if not refs or occurrence['type'] != 'Object':
                continue
            chain = geometry_chain(slot, refs)
            if not chain or chain['source']['node_types'] != ['mesh'] or chain['source'].get('merge'):
                continue
            found = True
            try:
                chain['source']['settings'] = native_import_settings(self.commands, graph, chain['graph_port'])
            except (RuntimeError, ValueError) as error:
                row.update(status='incomplete', detail=str(error))
                continue
            chain['slot_index'] = index
            row.update(status='complete', detail='Native mesh slot captured.', chain=chain)
        return rows if found else []

    def prepare(self, name, target_kind='compound'):
        """Return coverage drafts, including blocked compounds; perform no writes."""
        if target_kind == 'all':
            graph, graph_drafts, graph_notes = self.prepare(name, 'graph')
            other_graph, compound_drafts, compound_notes = self.prepare(name, 'compound')
            if other_graph != graph:
                raise ValueError('The graph identity changed during capture; drop it again.')
            return graph, graph_drafts + compound_drafts, graph_notes + compound_notes
        if target_kind not in ('graph', 'compound'):
            raise ValueError('Choose graph inputs, root compounds or both target kinds.')
        inspection = (inspect_graph_inputs(self.commands, self.graph(name), include_native_provenance=True)
                      if target_kind == 'graph' else self.inspect(name))
        self.last_inspection = inspection
        c, graph = self.commands, inspection['graph']
        usd_document, reference_cache = {}, {}
        if target_kind == 'compound' and any(
                {USD_STAGE_TYPE, 'string'} <= {i['type'] for i in t['inputs']} for t in inspection['compounds']):
            try:
                usd_document = graph_layout_document(c, graph)
            except (AttributeError, RuntimeError, TypeError, ValueError, KeyError):
                pass  # An unavailable definition cannot establish a prim-path binding.
        reader_observer = None
        match_retained = ConnectionScene(c, self).matching_saved_prim
        notes, drafts, sources = list(inspection['diagnostics']), [], {}
        for target in inspection['compounds']:
            if target.get('value_node'):
                continue  # Still a source and a graph-input consumer, even when renamed.
            rows, blockers = [], []
            if not all(inspection[key] for key in ('graph_inputs_known', 'root_identity_known', 'compounds_known')):
                blockers.append('The graph input inventory or root identity is unresolved.')
            if not target['inputs_known']:
                blockers.append('The compound input inventory is unresolved.')
            if (type(target['referenced']) is not bool or not isinstance(target['type_name'], str)
                    or not target['type_name'].strip()):
                blockers.append('The compound identity or reference state is unresolved.')
            for item in target['inputs']:
                try:
                    elements = self.geometry_elements_chain(graph, item)
                except (RuntimeError, ValueError):
                    elements = None  # The per-slot inspection retains individual failures and unrelated siblings.
                if elements:
                    rows.append({'input': item, 'status': 'complete', 'detail': 'Ordered geometry sources captured.',
                                 'chain': elements})
                    continue
                slots = self.named_mesh_slot_rows(graph, item)
                if slots:
                    rows.extend(slots)
                    notes.extend({'detail': row['input']['endpoint'] + ': ' + row['detail'], 'mesh': False}
                                 for row in slots if row['status'] != 'complete' and row['input']['mode'] != 'empty')
                    continue
                row = {'input': item, 'status': 'incomplete', 'detail': 'No observed route or supported empty-input template.',
                       'chain': None}
                rows.append(row)
                refs = [source for occurrence in item['contributions'] for source in occurrence['sources'] or []]
                if (target_kind == 'compound' and item['connections_known'] and item['mode'] == 'direct'
                        and len(refs) == 1 and refs[0].get('type_name') in (USD_ATTRIBUTE_READER, 'BifrostGraph,Core::Logic,if')):
                    try:
                        if reader_observer is None:
                            reader_observer = ConnectionScene(c, usd_capture=self)
                        reader = reader_observer.usd_attribute_route(graph, target['compound'], item['port'], item['type'])
                        if reader:
                            row['usd_reader_input'] = True
                            row['usd_reader_issue'] = 'Select an example USD file and prim on the attribute reader.'
                        if reader and reader['file'] and reader['prim']:
                            prop = reader['property']
                            facts = reader_observer.saved_usd_inventory(reader['file'], property_name=prop)
                            usd_type = next((p['property_type'] for p in facts['prims'] if p['path'] == reader['prim']), None)
                            if usd_reader_value_type(usd_type) == item['type']:
                                row.update(status='complete', detail='USD reader source can be selected.', chain={
                                    'port': item['port'], 'graph_port': item['port'], 'port_type': item['type'],
                                    'source': {'provider': 'usd_attribute', 'property': prop, 'usd_type': usd_type}})
                                continue
                            row['usd_reader_issue'] = f"The example prim needs a compatible {prop} attribute."
                    except (RuntimeError, ValueError, OSError, TypeError) as error:
                        if row.get('usd_reader_input'):
                            row['usd_reader_issue'] = str(error)  # An existing typed Bifrost wire may still be captured below.
                if (item['type'] in ('Object', OBJECT_ARRAY) and target.get('kind', 'compound') == 'compound'
                        and item['mode'] == 'direct' and refs and refs[0]['kind'] == 'root_node'):
                    try:
                        if refs[0].get('type_name') in (STOCK_USD_NODES['reader'], STOCK_USD_NODES['element']):
                            route = stock_usd_route(c, graph, target['compound'], item['port'], inspect_empty=True)
                        else:
                            route = None
                        if route:
                            row['usd_reader_input'] = True
                            if not route['file'] or not route['prim']:
                                raise ValueError('Set the example USD file and mesh prim on the reader, then drop the graph again.')
                            if reader_observer is None:
                                reader_observer = ConnectionScene(c, usd_capture=self)
                            stock_usd_selection(reader_observer.stock_usd_facts(route['file']), route['prim'], item['type'])
                            row.update(status='complete', detail='USD reader captured.', chain={
                                'port': item['port'], 'graph_port': item['port'], 'port_type': item['type'],
                                'source': {'provider': 'usd', 'attribute': 'mesh', 'node_types': []}})
                            continue
                        route = file_reader_route(c, graph, target['compound'], item['port'])
                        if route and (route['element'] is None) == (item['type'] == OBJECT_ARRAY):
                            row.update(status='complete', detail='File reader captured.', chain={
                                'port': item['port'], 'graph_port': item['port'], 'port_type': item['type'],
                                'source': {'provider': 'file', 'reader': route['kind'], 'attribute': route['output'],
                                           'node_types': []}})
                            continue
                    except (RuntimeError, ValueError) as error:
                        # A failed reader query leaves this port unresolved; other inputs on the dropped graph still qualify.
                        row['detail'] = str(error)
                        notes.append({'detail': item['endpoint'] + ': ' + str(error), 'mesh': False})
                        continue
                chain = geometry_chain(item, refs)
                if chain:
                    try:
                        chain['source']['settings'] = native_import_settings(c, graph, chain['graph_port'])
                        if target_kind == 'compound' and item['type'] == OBJECT_ARRAY:
                            chain['source']['element_layout'] = 'array'
                        row.update(status='complete', detail='Native geometry route captured.', chain=chain)
                    except (RuntimeError, ValueError) as error:
                        row.update(status='incomplete', detail=str(error))
                        notes.append({'detail': item['endpoint'] + ': ' + str(error), 'mesh': False})
                    continue
                try:
                    chain = self.typed_chain(graph, item, refs)
                except (RuntimeError, ValueError) as error:
                    chain = None
                    notes.append({'detail': item['endpoint'] + ': ' + str(error), 'mesh': False})
                if chain:
                    row.update(status='complete', detail='Existing Bifrost output captured; payload not verified.', chain=chain)
                    continue
                if array_element_type(item['type']):
                    try:
                        destinations = value_array_route(c, graph, item)
                        observed = []
                        for destination in destinations:
                            address = output_address(destination)
                            observed.append(self.output_source(*address, item['type']) if address else
                                            self.source(destination, collection=array_element_type(item['type'])))
                        if not observed:
                            row.update(detail='No external source is connected to the exposed graph input.',
                                       missing_source=any(ref['kind'] == 'graph_input' for ref in refs))
                            continue
                        if any(source is None for source in observed):
                            row.update(detail='An exposed graph input has no external source connection.', missing_source=True,
                                       missing_array_ports=[dest.removeprefix(graph + '.').partition('[')[0]
                                                            for dest, src in zip(destinations, observed) if src is None],
                                       partially_wired=any(source is not None for source in observed))
                            continue
                        requirements = {(source.get('provider', 'maya'), source['attribute'],
                                         source.get('contribution', 'scalar'), source.get('output_type_name'))
                                        for source in observed}
                        if len(requirements) != 1:
                            raise ValueError('Array sources use different requirements; use one common source contract.')
                        provider, attribute, contribution, output_type_name = requirements.pop()
                        if contribution == 'array' and len(observed) != 1:
                            raise ValueError('Select one whole-array output; combining array-valued producers is not supported.')
                        source = {'provider': provider, 'attribute': attribute, 'contribution': contribution,
                                  'node_types': sorted({node_type for entry in observed for node_type in entry.get('node_types', [])})}
                        if provider == 'bifrost':
                            source['output_type_name'] = output_type_name
                        # Keep example source names in the table; the portable mapping stores only their requirements.
                        labels = []
                        for destination, entry in zip(destinations, observed):
                            address = output_address(destination)
                            if address:
                                labels.append(address[1].lstrip('/') + '.' + address[2])
                            elif entry.get('object'):
                                labels.append(scene_label(entry['object']) + '.' + entry['attribute'])
                        row.update(status='complete', source_label=', '.join(labels),
                                   detail='Value source requirements captured from wiring.', chain={
                            'port': item['port'], 'graph_port': item['port'], 'port_type': item['type'], 'source': source})
                    except (RuntimeError, ValueError) as error:
                        row.update(status='incomplete', detail=str(error))
                        notes.append({'detail': item['endpoint'] + ': ' + str(error), 'mesh': False})
                    continue
                if item['type'] not in VALUE_TYPES:
                    if item['mode'] == 'empty' and item['connections_known'] and item['type']:
                        continue  # The Value row already explains an input using its own default.
                    if (item['mode'] == 'direct' and len(refs) == 1 and refs[0]['kind'] == 'graph_input'
                            and refs[0].get('provenance', {}).get('state') == 'unconnected'):
                        row.update(detail='The graph input has no external source connection.', missing_source=True)
                        continue
                    mesh = False
                    exposures = [ref['port'] for ref in refs if ref['kind'] == 'graph_input']
                    try:
                        object_input = item['type'] in ('Object', 'Amino::Object', 'array<Object>', 'array<Amino::Object>')
                        nodes = [node for port in exposures if object_input for node in c.listConnections(
                            graph + '.' + port, source=True, destination=False, shapes=True) or []]
                        mesh = bool(nodes) and all(c.nodeType(node) == 'mesh' for node in nodes)
                    except RuntimeError:
                        pass
                    if not item['connections_known'] or not item['type'] or item['mode'] in ('unknown', 'ambiguous'):
                        row.update(status='incomplete', detail='The input type or incoming route is unresolved.')
                    elif item['mode'] == 'fanin':
                        slots = [part['endpoint'].rsplit('.', 1)[-1] for part in item['contributions'] if part['sources']]
                        if slots:
                            children = 'child slot “{}”'.format(slots[0]) if len(slots) == 1 else '{} wired child slots'.format(len(slots))
                            row.update(status='unrecognized', detail='Define Mapping cannot record {} on this {} input.'.format(children, item['type']))
                        else:
                            row.update(status='unrecognized', detail='The child slots on this input have no incoming connections.')
                    else:
                        reason = next((ref['provenance']['error'] for ref in refs if ref.get('provenance', {}).get('error')), None)
                        row.update(status='unrecognized', detail=reason or 'No mapping found for this {} connection.'.format(item['type']))
                    notes.append({'detail': item['endpoint'] + ': ' + row['detail'], 'mesh': mesh})
                    continue
                if item['mode'] != 'direct' or len(refs) != 1:
                    if item['mode'] in ('unknown', 'ambiguous'):
                        notes.append({'detail': item['endpoint'] + ': incoming route is unresolved', 'mesh': False})
                        row['detail'] = 'The incoming route is unresolved.'
                    elif item['mode'] != 'empty':
                        row.update(status='unrecognized', detail='No supported direct value route.')
                    continue
                ref = refs[0]
                if ref['kind'] == 'root_node':
                    try:
                        source = self.output_source(graph, ref['node'], ref['port'], item['type'])
                        row.update(status='complete', detail='Existing typed output requirement captured.', chain={
                            'port': item['port'], 'graph_port': item['port'], 'port_type': item['type'], 'source': source})
                    except (RuntimeError, ValueError) as error:
                        row.update(status='incomplete', detail=str(error))
                        notes.append({'detail': item['endpoint'] + ': ' + str(error), 'mesh': False})
                    continue
                if ref['kind'] != 'graph_input' or ref['type'] != item['type']:
                    notes.append({'detail': item['endpoint'] + ': no matching direct graph-input route', 'mesh': False})
                    row.update(status='unrecognized', detail='No matching direct graph-input route.')
                    continue
                port = ref['port']
                if port not in sources:
                    try:
                        sources[port] = (self.source(graph + '.' + port), None)
                    except (RuntimeError, ValueError) as error:
                        sources[port] = (None, str(error))
                        notes.append({'detail': '{}: {}'.format(port, error), 'mesh': False})
                source, error = sources[port]
                if error is not None:
                    row.update(status='unrecognized', detail=error)
                elif source is None:
                    row.update(detail='The graph input has no direct DAG attribute source.', missing_source=True)
                else:
                    row.update(status='complete', detail='Direct DAG value route captured.', chain={
                        'port': item['port'], 'graph_port': port, 'port_type': item['type'], 'source': source})
            if target.get('kind', 'compound') == 'compound':
                self.usd_pair_rows(graph, inspection, target, rows, usd_document, reference_cache)
            drafts.append(CaptureDraft(graph, target, rows, blockers, match_retained))
        return graph, drafts, notes

    def capture(self, name, target_kind='compound', include_drafts=False):
        if include_drafts:
            graph, drafts, notes = self.prepare(name, target_kind)
            # A second capture could offer a preset for a route the first inspection saw changing mid-drop.
            # Build both the ready-to-use presets and the editable input table from those same observations.
            try:
                existing = self._complete_candidates(graph, drafts, notes)
            except ValueError:
                existing = []
            # A row whose status explains it needs no note as well.
            handled = tuple(row['input']['endpoint'] + ': ' for draft in drafts
                            for row in draft.rows if 'usd' in row or input_wiring(row) is not None)
            notes = [note for note in notes if not note['detail'].startswith(handled)] if handled else notes
            candidates = []
            for draft in drafts:
                target = draft.target
                # A complete-chain preset from _complete_candidates; it still serves a target that needs no editable table.
                legacy = next((item for item in existing if item['compound'] == target['compound']), None)
                # Object rows take settings and Mesh or curve, and a row left out or in a USD pair shows its state:
                # each needs the draft's table.
                needs_draft = any(
                    row.get('missing_source') or 'usd' in row or input_wiring(row) == 'not_exposed'
                    or (row.get('chain') or {}).get('source', {}).get('provider') == 'usd_attribute'
                    or target.get('kind', 'compound') == 'compound' and (
                        row['input']['type'] in OBJECT_TYPES or row['input'].get('mode') == 'empty')
                    for row in draft.rows)
                if legacy is not None and not needs_draft:
                    # Its draft stays out of the table, but builds the preset when it joins other targets.
                    candidates.append(dict(legacy, capture_draft=draft))
                    continue
                label = 'Graph Inputs' if target.get('kind') == 'graph' else target['compound'].lstrip('/')
                if legacy is not None:
                    mapped = {mapping['port'] for mapping in legacy['preset']['mappings']}
                    for row in draft.rows:
                        if row['input']['port'] not in mapped and 'usd' not in row:
                            draft.set_included(row['input']['port'], False)
                candidates.append({'compound': target['compound'], 'label': label, 'inputs': target['inputs'],
                    'draft': draft, 'preset': draft.value_preset() if draft.ready else empty_preset(),
                    'capture_notes': [note for note in notes if note['detail'].startswith(target['compound'] + '.')]})
            if not candidates:
                raise ValueError('No known graph-input or root-compound target is available for capture.')
            return graph, candidates, notes
        graph, drafts, notes = self.prepare(name, target_kind)
        candidates = self._complete_candidates(graph, drafts, notes)
        if not candidates:
            missing = [draft.target['compound'] + '.' + row['input']['port']
                       for draft in drafts for row in draft.rows if row.get('missing_source')]
            detail = '\n'.join(note['detail'] for note in notes[:5])
            raise ValueError('No supported complete DAG → graph input → root compound input chains found.'
                             + ('\nNo external nodes are connected for these graph-exposed inputs: ' + ', '.join(missing) + '.' if missing else '')
                             + ('\n' + detail if detail else ''))
        return graph, candidates, notes

    def _complete_candidates(self, graph, drafts, notes):
        """Assemble complete-chain candidates without taking a second graph snapshot."""
        candidates = []
        for draft in drafts:
            target = draft.target
            compound = target['compound']
            chains = [row['chain'] for row in draft.rows if row['chain'] is not None and not same_graph_output(row)]
            if chains and not draft._blockers and target['referenced'] is not None:
                type_name = target['type_name'] if target['referenced'] else None
                if target['referenced'] and not type_name:
                    continue
                candidates.append({'compound': compound, 'inputs': target['inputs'],
                                   'preset': captured_preset(type_name, chains,
                                       'Graph Inputs' if target.get('kind') == 'graph' else compound.lstrip('/'),
                                       target.get('kind', 'compound'))})
        for candidate in candidates:
            graph_ports = {ref['port'] for item in candidate['inputs'] for part in item['contributions']
                           for ref in part['sources'] or [] if ref.get('kind') == 'graph_input'}
            graph_ports.update(mapping['graph_port'] for mapping in candidate['preset']['mappings'])
            prefixes = (candidate['compound'] + '.',) + tuple(port + ': ' for port in graph_ports)
            candidate['capture_notes'] = [note for note in notes if note['detail'].startswith(prefixes)]
        return candidates

    def listed_targets(self, graph, candidates, notes):
        """Find targets with observed mappings, recognizable USD sources, or an input the connector can fill.
        A file node offered only for an open input must have an output leading to another node.

        Every rule here reads wiring, never whether a node is Bifrost's own. Maya cannot say that: a compound query
        fails with `not a compound name` only on a bare operator such as get_from_array, while Bifrost's shipped
        compounds, such as read_Bifrost_object, are referenced compounds like a studio's or an artist's. No namespace is
        reserved to Bifrost, and Bifrost adds namespaces as it adds nodes, so a namespace never decides it either."""
        c, leads = self.commands, {}

        def leads_on(node):
            if node not in leads:
                try:
                    leads[node] = any(query_list(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=port))
                                      for port in query_list(c.vnnNode(graph, node, listPorts=True, outputPort=True)))
                except (RuntimeError, ValueError, TypeError):
                    leads[node] = True  # Wiring that cannot be read keeps the node listed.
            return leads[node]

        def open_input(rows, item, mesh_slots):
            if any(part['endpoint'] in mesh_slots for part in item['contributions']):
                return True
            row = rows.get(item['port'], {})
            if same_graph_output(row):
                return False
            source = (row.get('chain') or {}).get('source') or {}
            if source.get('element_layout') or source.get('provider') in ('usd', 'usd_attribute'):
                return True  # Connect takes over the stock USD reader's wiring.
            # A wire from a graph input, such as Connect's import or a dragged Input by path node, leaves the input open.
            return not any(ref.get('kind') == 'root_node' and ref.get('type_name')
                           for part in item['contributions'] for ref in part['sources'] or [])

        inventory = {item['compound']: item['inputs'] for item in candidates if item.get('inputs') is not None}
        listed = []
        for candidate in candidates:
            node = candidate['compound']
            draft = candidate.get('draft') or candidate.get('capture_draft')
            if node not in inventory:  # An inventory that was not read keeps the choice listed.
                listed.append(candidate)
                continue
            observed = draft.rows if draft is not None else ()
            rows = {row['input']['port']: row for row in observed}
            mesh_slots = {row['input']['endpoint'] for row in rows.values() if 'slot_index' in (row.get('chain') or {})}
            inputs = [item for item in inventory[node] if fillable_type(item['type']) or
                      (rows.get(item['port'], {}).get('chain') or {}).get('source', {}).get('provider') == 'usd_attribute']
            if node == '/':
                keep = bool(inputs)  # Graph Inputs: Maya feeds each one.
            elif any((row.get('chain') and not same_graph_output(row)) or usd_source_input(row) for row in observed):
                # External mappings and recognized USD routes can supply a source the artist chooses.
                keep = True
            else:
                keep = any(open_input(rows, item, mesh_slots) for item in inputs)
                if keep and any(item['port'] in FILE_NAME_PORTS and item['type'] == 'string' for item in inventory[node]):
                    keep = leads_on(node)
            if keep:
                listed.append(candidate)
        if any(item['compound'] != '/' for item in listed):  # Graph Inputs only for a graph with no node to target.
            listed = [item for item in listed if item['compound'] != '/']
        hidden = tuple(node + '.' for node in {item['compound'] for item in candidates} - {item['compound'] for item in listed})
        return listed, [note for note in notes if not note['detail'].startswith(hidden)] if hidden else notes

# =====================================================================================================================
# Source selection: the objects, files and USD prims an artist picks for one role, in order. No scene access.
# =====================================================================================================================

class SourceSelection:
    """Transient source inventory and ordered contributions; no scene or preset writes."""

    def __init__(self, sources, contributions=(), stages=None, multiple=True, minimum=0, stage_tips=None, folders=None,
                 usd_heading='USD', followed_proxy=None):
        self.sources, self.stages = {}, dict(stages or {})
        self.usd_heading = usd_heading
        self.stage_tips, self.folders = dict(stage_tips or {}), dict(folders or {})
        self.multiple, self.minimum = bool(multiple), minimum
        self._items, self._next_id, self.revision = [], 0, 0
        if type(minimum) is not int or minimum < 0 or (not multiple and minimum > 1):
            raise ValueError('Invalid selection cardinality.')
        if any(not isinstance(key, str) or not key or not isinstance(label, str) or not label
               for key, label in self.stages.items()):
            raise ValueError('USD stages need explicit identities and display labels.')
        addresses = set()
        for raw in sources:
            source = deepcopy(raw)
            identity, provider, path = (source.get(key) for key in ('id', 'provider', 'path'))
            stage = source.get('stage', '')
            separator = '|' if provider == 'maya' else '/'
            if (not isinstance(identity, str) or not identity or identity in self.sources
                    or provider not in ('maya', 'usd', 'bifrost', 'file') or not isinstance(path, str)
                    or not path.startswith(separator) or not path.strip(separator)
                    or any(not part for part in path.split(separator)[1:])
                    or (provider == 'usd' and stage not in self.stages)
                    or (provider == 'file' and stage not in self.folders)
                    or (provider not in ('usd', 'file') and stage)):
                raise ValueError('Sources need unique identities and full provider-qualified paths.')
            address = (provider, stage, path)
            if address in addresses:
                raise ValueError('Two source identities refer to the same source occurrence.')
            addresses.add(address)
            source.update(stage=stage, label=source.get('label') or path.rsplit(separator, 1)[-1],
                          available=source.get('available', True), aggregate=source.get('aggregate', False))
            self.sources[identity] = source
        # The scene and the file remain distinct bindings, even when the picker draws one hierarchy.
        self.stage_files = {}
        for source in self.sources.values():
            stage = source['stage']
            if source.get('usd_file') and stage not in self.stage_files:
                self.stage_files[stage] = usd_file_key(source['usd_file'])
        self.stage_groups, self.tree_stages = {}, {}
        by_file = {}
        for stage in self.stages:
            filename = self.stage_files.get(stage)
            group = by_file.setdefault(filename, stage) if filename else stage
            self.tree_stages[stage] = group
            self.stage_groups.setdefault(group, []).append(stage)

        seen = set()
        for raw in contributions:
            item = deepcopy(raw)
            if (not isinstance(item.get('id'), str) or not item['id'] or item['id'] in seen
                    or item.get('source') not in self.sources):
                raise ValueError('Contributions need distinct identities and known source occurrences.')
            seen.add(item['id'])
            self._items.append(item)
        if not self.multiple and len(self._items) > 1:
            raise ValueError('Single-source selection cannot contain several contributions.')
        self._used_ids = seen
        self._branches = {}
        for source in self.sources.values():
            provider, stage = source['provider'], source['stage']
            if provider == 'usd' and not source['available']:
                continue  # A missing ordered entry can still be removed from Selected.
            separator = '|' if provider == 'maya' else '/'
            stage = self.tree_stages[stage] if provider == 'usd' else stage
            root = (provider, stage, separator)
            self._branches.setdefault(root, {'key': root, 'label': '', 'source': None, 'children': []})
            parent, parts = root, []
            for component in source['path'].split(separator)[1:]:
                parts.append(component)
                key = provider, stage, separator + separator.join(parts)
                if key not in self._branches:
                    self._branches[key] = {'key': key, 'label': component, 'source': None, 'children': []}
                    self._branches[parent]['children'].append(key)
                parent = key
            branch = self._branches[parent]
            if provider == 'usd':
                branch.setdefault('routes', {})[source['stage']] = source['id']
            if branch['source'] is None or (provider == 'usd' and source['stage'].startswith('file:')
                                            and self.sources[branch['source']]['stage'].startswith('outliner:')):
                branch['source'] = source['id']
        if followed_proxy and not self.multiple:
            for branch in self._branches.values():
                inherited = branch.get('routes', {}).get('outliner:' + followed_proxy)
                if inherited:
                    branch['source'] = inherited

    @property
    def contributions(self):
        return deepcopy(self._items)

    def edit_copy(self):
        """A copy whose contributions edit apart from this selection. The inventory (sources, stages, folders and the
        branch tree) is built once in __init__ and only read afterwards, so the copy shares it."""
        result = copy(self)
        result._items, result._used_ids = deepcopy(self._items), set(self._used_ids)
        return result

    def path_label(self, key):
        provider, stage, path = key
        parts = [part for part in path.split('|' if provider == 'maya' else '/') if part]
        prefix = ((['Maya'] if self.stages or self.folders else []) if provider == 'maya' else
                  ['Bifrost'] if provider == 'bifrost' else ['Files', self.folders[stage]] if provider == 'file'
                  else [self.usd_heading, self.stages[stage]])
        return ' > '.join(prefix + parts)

    def source_path_label(self, source_id):
        source = self.sources[source_id]
        return self.path_label((source['provider'], source['stage'], source['path']))

    def ordered_items(self):
        return [dict(deepcopy(item), ordinal=ordinal) for ordinal, item in enumerate(self._items, 1)]

    def members_under(self, key):
        """Resolve from the whole inventory, independent of the current search filter."""
        if key not in self._branches:
            raise ValueError('The source parent is no longer available.')
        result = []

        def visit(branch_key):
            branch = self._branches[branch_key]
            identity = branch['source']
            if identity is not None:
                if self.sources[identity]['available']:
                    result.append(identity)
                if self.sources[identity]['aggregate']:
                    return
            for child in branch['children']:
                visit(child)

        for child in self._branches[key]['children']:
            visit(child)
        return result

    def tree_key(self, identity):
        source = self.sources[identity]
        stage = source['stage']
        return source['provider'], self.tree_stages.get(stage, stage), source['path']

    def source_at_leaf(self, identity):
        return self._branches[self.tree_key(identity)]['source']

    def prim_routes(self, identity):
        if identity is None or self.sources[identity]['provider'] != 'usd':
            return {}
        return self._branches.get(self.tree_key(identity), {}).get('routes', {})

    def usd_file_note(self, identity):
        source = self.sources[identity]
        filename = source.get('usd_file')
        if not filename:
            return ''
        stage = source['stage']
        proxies = source.get('open_proxies') or tuple(key[len('outliner:'):] for key in self.prim_routes(identity)
                                                      if key.startswith('outliner:'))
        names = [proxy_label(proxy) for proxy in proxies]
        labels = {proxy: (proxy if names.count(name) > 1 else name) for proxy, name in zip(proxies, names)}
        if stage.startswith('outliner:'):
            proxy = stage[len('outliner:'):]
            return 'Follows {} · currently {}'.format(labels.get(proxy, proxy_label(proxy)), os.path.basename(filename))
        if labels and not source.get('lock_notice'):
            return '{} is open in Maya as {}.'.format(os.path.basename(filename), ', '.join(labels.values()))
        return ''

    def source_tree(self, provider, stage=''):
        root = provider, stage, '|' if provider == 'maya' else '/'

        def branch(key):
            entry = self._branches[key]
            return dict(entry, children=[branch(child) for child in entry['children']])

        return [branch(key) for key in self._branches.get(root, {}).get('children', [])]

    def source_draggable(self, key):
        """Structural rows batch direct objects or at least two immediate object folders."""
        branch = self._branches.get(tuple(key))
        if not self.multiple or not branch or key[2] in ('|', '/'):
            return False
        source = self.sources.get(branch['source'])
        if source:
            return source['available']

        def direct_objects(parent):
            return any(self.sources.get(self._branches[child]['source'], {}).get('available', False)
                       for child in parent['children'])

        return direct_objects(branch) or sum(
            1 for child in branch['children'] if not self._branches[child]['source']
            and direct_objects(self._branches[child])) >= 2

    def _new_item(self, source_id):
        while 'pending:' + str(self._next_id) in self._used_ids:
            self._next_id += 1
        identity = 'pending:' + str(self._next_id)
        self._next_id += 1
        self._used_ids.add(identity)
        return {'id': identity, 'source': source_id}

    def _replace(self, items):
        if items != self._items:
            self._items = items
            self.revision += 1

    def overlapping_sources(self, source_ids):
        existing = {item['source'] for item in self._items}
        return [identity for identity in dict.fromkeys(source_ids) if identity in existing]

    def add_sources(self, source_ids, before=None, action='add'):
        """Insert one source batch; Reorder preserves every existing occurrence."""
        identities = list(dict.fromkeys(source_ids))
        if not identities:
            return []
        if any(identity not in self.sources or not self.sources[identity]['available'] for identity in identities):
            raise ValueError('The requested source is unavailable; reinspect before adding it.')
        if not self.multiple:
            if len(identities) != 1:
                raise ValueError('Choose one source, not a parent containing several sources.')
            current = next((item for item in self._items if item['source'] == identities[0]), None)
            item = current or self._new_item(identities[0])
            self._replace([item])
            return [item['id']]
        if action not in ('add', 'repeat', 'reorder'):
            raise ValueError('Choose Repeat, Reorder or Cancel.')
        if action == 'add' and self.overlapping_sources(identities):
            raise ValueError('These sources are already selected; choose Repeat or Reorder.')
        if before is not None and not any(item['id'] == before for item in self._items):
            raise ValueError('The drop position changed; try again.')
        boundary = next((index for index, item in enumerate(self._items) if item['id'] == before), len(self._items))
        reuse = {}
        if action == 'reorder':
            wanted = set(identities)
            for item in self._items:
                if item['source'] in wanted:
                    reuse.setdefault(item['source'], []).append(item)
        moving = {item['id'] for entries in reuse.values() for item in entries}
        position = sum(item['id'] not in moving for item in self._items[:boundary])
        rest = [item for item in self._items if item['id'] not in moving]
        batch = []
        for identity in identities:
            batch.extend(reuse[identity] if identity in reuse else [self._new_item(identity)])
        self._replace(rest[:position] + batch + rest[position:])
        return [item['id'] for item in batch]

    def remove_object(self, identity):
        if not any(item['id'] == identity for item in self._items):
            raise ValueError('The selected contribution changed; reinspect before removing it.')
        self._replace([item for item in self._items if item['id'] != identity])

    def move_objects(self, identities, before=None):
        selected = set(identities)
        moving = [item for item in self._items if item['id'] in selected]
        if not moving or len(moving) != len(selected):
            raise ValueError('The selected contributions changed before the move.')
        if before is not None and not any(item['id'] == before for item in self._items):
            raise ValueError('The drop position changed; try again.')
        boundary = next((index for index, item in enumerate(self._items) if item['id'] == before), len(self._items))
        position = sum(item['id'] not in selected for item in self._items[:boundary])
        rest = [item for item in self._items if item['id'] not in selected]
        self._replace(rest[:position] + moving + rest[position:])

    def confirm(self):
        if len(self._items) < self.minimum:
            raise ValueError('Select at least {} input{}.'.format(self.minimum, '' if self.minimum == 1 else 's'))
        if any(not self.sources[item['source']]['available'] for item in self._items):
            raise ValueError('A selected source is unavailable; remove it or reinspect the scene.')
        return self.contributions


# =====================================================================================================================
# Connection engine: scan the scene for targets, plan each change in full, apply it through one journal, verify
# it by reading back, and replay the journal's inverses on failure. Every connection edit happens here; the
# RenderSettings service near the top of the file also updates the outlets of bridges it owns.
# =====================================================================================================================

def query_list(value):
    """Normalize empty Maya queries and scalar strings at the adapter boundary."""
    return [] if value is None else [value] if isinstance(value, str) else list(value)


def root_peers(commands, graph, node, port):
    """The endpoints wired to one port of a root node, each as '/node.port'."""
    return ['/' + item.lstrip('/') for item in query_list(commands.vnnNode(graph, node, listConnectedNodes=True,
                                                                           connectedTo=port))]


def usd_file_stamp(path):
    # The isolated USD reader records these same fields. A publisher can replace a file and preserve its date and size.
    stat = os.stat(path)
    return [stat.st_mtime_ns, stat.st_size, stat.st_ctime_ns, stat.st_dev, stat.st_ino]


def usd_layer_disk_path(path):
    from pxr import Ar
    outer = Ar.SplitPackageRelativePathOuter(path)[0] if Ar.IsPackageRelativePath(path) else path
    return usd_file_key(outer)


def only_camera_navigation(stage, session):
    """MayaUSD stores camera tumble pivots and center of interest in the session while navigating."""
    from pxr import Sdf
    if session.pseudoRoot.ListInfoKeys() or not session.rootPrims:
        return False
    navigation_keys = {'center-of-interest', 'tumble-pivot-x', 'tumble-pivot-y', 'tumble-pivot-z'}
    pending = list(session.rootPrims)
    while pending:
        prim = pending.pop()
        if (prim.specifier != Sdf.SpecifierOver or prim.properties or prim.variantSets
                or set(prim.ListInfoKeys()) - {'specifier', 'customData'}):
            return False
        children = list(prim.nameChildren)
        if prim.HasInfo('customData'):
            data = prim.GetInfo('customData')
            camera = stage.GetPrimAtPath(prim.path)
            values = data.get('Autodesk')
            if (not camera or camera.GetTypeName() != 'Camera' or set(data) != {'Autodesk'}
                    or not isinstance(values, dict) or not values or not set(values) <= navigation_keys
                    or not all(isinstance(value, float) for value in values.values())):
                return False
        elif not children:
            return False
        pending.extend(children)
    return True


def usd_stage_edits(stage):
    """Return the backing root and layers with unsaved opinions, ignoring MayaUSD's initial unshared wrapper."""
    from pxr import Sdf
    root = stage.GetRootLayer()
    dirty = [layer for layer in stage.GetUsedLayers() if layer.dirty and not (layer.anonymous and layer.empty)]
    session = stage.GetSessionLayer()
    if session in dirty and session.anonymous and only_camera_navigation(stage, session):
        dirty.remove(session)
    backing = root
    shared = root.customLayerData.get('mayaSharedLayers') if root.anonymous else None
    if shared and len(shared) == 1:
        backing = Sdf.Layer.Find(shared[0])
        # MayaUSD authors the source sublayer and copies its FPS/TCPS even on a newly opened private stage.
        if root in dirty and backing and not root.rootPrims and list(root.subLayerPaths) == list(shared):
            fields = set(root.pseudoRoot.ListInfoKeys()) - {'subLayers', 'subLayerOffsets', 'customLayerData'}
            if (set(root.customLayerData) == {'mayaSharedLayers'} and root.subLayerOffsets[0] == Sdf.LayerOffset()
                    and fields <= {'framesPerSecond', 'timeCodesPerSecond'}
                    and all(root.pseudoRoot.GetInfo(k) == backing.pseudoRoot.GetInfo(k)
                            and backing.pseudoRoot.HasInfo(k) for k in fields)):
                dirty.remove(root)
    return (backing.realPath if backing else ''), dirty


def usd_revision_matches(revision):
    """Check the root and contributing files, including replacement by a file with the same date and size."""
    try:
        return bool(revision) and all(usd_file_stamp(path) == stamp for path, stamp in revision.items())
    except OSError:
        return False


class _SharedUsdReload(ValueError):
    """MayaUSD acquired a layer after the picker's read-only check."""


class ConnectionScene:
    """Read topology, prepare explicit edits, and restore only this operation on failure.

    One operation is a transaction. plan() computes every action from a fresh scan. apply() plans again and requires
    the identical plan, so nothing changed after the artist confirmed. Each action records how to undo itself in a
    journal; a guard runs before every action and a verify step reads the result back. On any failure the journal's
    inverses run in reverse order, inside the same undo chunk."""

    def __init__(self, commands=cmds, usd_capture=None):
        self.commands = commands
        self.usd_capture = usd_capture or MappingCapture(commands)
        self._usd_time_facts = {}
        self._usd_opener_reads = {}  # Handle, file, observed layer revisions, and whether the opener verified that read.
        self._graph_handles, self._graph_lifetime = {}, 0

    def usd_camera_facts(self, filename, fresh=False):
        """Inventory the saved composition without reusing Maya's potentially dirty layer cache."""
        return self.saved_usd_inventory(filename, fresh=fresh)

    def saved_usd_inventory(self, filename, *, mesh_details=False, fresh=False, property_name=None):
        return read_saved_usd_inventory(filename, mesh_details=mesh_details, fresh=fresh, property_name=property_name)

    def matching_saved_prim(self, graph, path, schema):
        """Find one compatible saved composition among this graph's openers and the scene's file-backed stages."""
        if not path or not schema:
            return None
        c, files = self.commands, {}
        try:
            proxies = set(query_list(c.ls(type='mayaUsdProxyShape', long=True)))
            for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
                node = '/' + name.lstrip('/')
                if c.vnnNode(graph, node, queryTypeName=True) == STOCK_USD_NODES['stage']:
                    stage = self.opener_stage(graph, node)
                    if stage and stage['proxy']:
                        proxies.add(stage['proxy'])
                    elif stage and os.path.isabs(stage['file']) and os.path.isfile(stage['file']):
                        files.setdefault(usd_file_key(stage['file']), stage['file'])
            for proxy in sorted(proxies):
                if c.connectionInfo(proxy + '.stageCacheId', sourceFromDestination=True):
                    continue  # A graph preview is not an independent saved Stage.
                filename = c.getAttr(proxy + '.filePath')
                if filename and os.path.isabs(filename) and os.path.isfile(filename):
                    files.setdefault(usd_file_key(filename), filename)
            found = None
            for filename in files.values():
                prims = self.saved_usd_inventory(filename)['prims']
                if any(p['path'] == path and usd_type_matches(p['type'], schema) for p in prims):
                    if found is not None:
                        return None
                    found = filename
            return found
        except (OSError, RuntimeError, TypeError, ValueError, ImportError):
            return None  # Without a complete inventory the author can still include the mapping manually.

    def usd_time_metadata(self, filename):
        """Resolve saved-file time units at configuration time, never camera values or per-frame evaluation."""
        before = usd_file_stamp(filename)
        cached = self._usd_time_facts.get(filename)
        if cached and cached[0] == before:
            return deepcopy(cached[1])
        facts = render_settings_query(filename, prim_path='', inventory=False)
        rate = self.usd_sample_number(facts.get('time_codes_per_second'))
        if facts.get('error') or rate <= 0:
            raise ValueError('The saved USD file needs a positive time-code rate: ' + filename)
        if usd_file_stamp(filename) != before:
            raise ValueError('The USD file changed during time-unit inspection; choose it again.')
        result = {'version': 1, 'file': filename, 'rate': rate}
        self._usd_time_facts[filename] = (before, result)
        return deepcopy(result)

    def stock_usd_facts(self, filename):
        """Saved prims and mesh facts, refreshed when any contributing file changes."""
        return self.saved_usd_inventory(filename, mesh_details=True)

    def render_settings_facts(self, filename):
        return read_saved_usd_inventory(filename, subject='The saved render-settings stage')

    def source_usd_facts(self, role, filename):
        if usd_attribute_role(role):
            return self.saved_usd_inventory(filename, property_name=role['property'])
        if role.get('usd', {}).get('file_only'):
            return self.usd_camera_facts(filename)
        return self.render_settings_facts(filename) if render_settings_role(role) else self.stock_usd_facts(filename)

    def source_object_type(self, role, path, stage_types):
        """Read the type of a displayed source. Share each USD inventory across rows of this refresh."""
        pick = usd_pick(path)
        if pick:
            filename = pick['file'] or self.usd_stage_file(pick['proxy'])
            if filename not in stage_types:
                stage_types[filename] = {}  # One attempt per stage, even when its file is unavailable.
                facts = self.source_usd_facts(role, filename)
                stage_types[filename] = {item['path']: item['type'] or 'Untyped USD prim' for item in facts['prims']}
            return stage_types[filename].get(pick['prim'], 'Unavailable')
        filename = file_address(path)
        if filename:
            reader = file_reader_kind(filename)
            kind = FILE_READERS[reader]['label'] if reader else os.path.splitext(filename)[1][1:].upper()
            return kind + ' file' if kind else 'File'
        address = output_address(path)
        if address:
            definition = self.commands.vnnNode(address[0], address[1], queryTypeName=True)
            return definition.rsplit(',', 1)[-1] if definition else 'Bifrost compound'
        if not self.commands.objExists(path):
            return 'Unavailable'
        if role.get('nodes', {}).get('shape'):
            shapes = query_list(self.commands.listRelatives(path, shapes=True, noIntermediate=True, fullPath=True))
            if len(shapes) == 1:
                path = shapes[0]
        kind = self.commands.nodeType(path)
        return {'nurbsCurve': 'NURBS Curve', 'nurbsSurface': 'NURBS Surface'}.get(kind, kind[:1].upper() + kind[1:])

    def source_nodes(self, role, path):
        c = self.commands
        address = output_address(path)
        if address:
            if not value_role(role) or role.get('provider') != 'bifrost' or c.nodeType(address[0]) not in GRAPH_TYPES:
                raise ValueError('The selected source is not an allowed Bifrost output.')
            return {'graph': address[0]}
        if not c.objExists(path):
            raise ValueError('The selected source object no longer exists: ' + path)
        if render_settings_role(role):
            if path != 'defaultResolution' or c.nodeType(path) != 'resolution':
                raise ValueError('Choose Maya defaultResolution or a USD RenderSettings prim.')
            return {'object': path}
        if value_role(role):
            families = geometry_families(role) if takes_geometry_sources(role) else role.get('node_types')
            if (file_role(role) or role.get('provider', 'maya') != (
                    'native' if geometry_role(role) else 'usd' if stock_usd_role(role) else 'maya')
                    or (families and c.nodeType(path) not in families)):
                raise ValueError('The selected object has the wrong source node type.')
            if takes_geometry_sources(role) and (c.getAttr(path + '.intermediateObject')
                                        or c.ls(path, long=True, allPaths=True) != [path]):
                raise ValueError('Choose one visible, uninstanced shape: ' + path)
            return {'object': path}
        required = role['nodes']
        result = {'transform': path}
        if 'transform' in required and c.nodeType(path) != required['transform']:
            raise ValueError('The selected transform has the wrong node type.')
        if 'shape' in required:
            shapes = query_list(c.listRelatives(path, shapes=True, noIntermediate=True, fullPath=True))
            if len(shapes) != 1 or c.nodeType(shapes[0]) != required['shape']:
                raise ValueError('Choose an object with one unambiguous {} shape.'.format(required['shape']))
            result['shape'] = shapes[0]
        return result

    def source_plug(self, role, path, mapping):
        expected = (mapping['port_type'] if role.get('contribution') == 'array' else
                    array_element_type(mapping['port_type']) or mapping['port_type'])
        address = output_address(path)
        if address:
            self.source_nodes(role, path)
            signature = output_signature(self.commands, *address)
            if (address[2] != mapping['attribute'] or signature['type'] != expected
                    or role.get('output_type_name') and signature['type_name'] != role['output_type_name']):
                raise ValueError('The selected Bifrost output no longer satisfies this mapping.')
            return path
        from maya.api import OpenMaya as om
        node = self.source_nodes(role, path)[mapping['node']]
        attribute_name = (GEOMETRY_ATTRIBUTES[self.commands.nodeType(node)] if mapping['attribute'] in (EITHER_ATTRIBUTE, 'mesh')
                          and takes_geometry_sources(role) else mapping['attribute'])
        selection = om.MSelectionList()
        selection.add(node + '.' + attribute_name)
        plug = selection.getPlug(0)
        attribute = om.MFnAttribute(plug.attribute())
        if not attribute.readable:
            raise ValueError('The mapped source must be a readable value attribute.')
        if plug.isArray:
            if (role.get('contribution') != 'array' or self.commands.nodeType(node) not in GRAPH_TYPES
                    or mapping['attribute'] not in native_source_names(self.commands.vnnCompound(
                        node, '/', listPorts=True, outputPort=True))
                    or self.commands.vnnCompound(node, '/', queryPortDataType=mapping['attribute']) != expected):
                raise ValueError('The mapped array needs a compatible existing Bifrost output.')
            return node + '.' + mapping['attribute']
        if role.get('contribution') == 'array':
            raise ValueError('The mapped whole-array output is no longer an array.')
        if plug.isElement:
            if not attribute.worldSpace:
                raise ValueError('Only world-space instance array elements are supported.')
            selection.clear()
            selection.add(node)
            dag = selection.getDagPath(0)
            plug = plug.array().elementByLogicalIndex(dag.instanceNumber())
        name = plug.partialName(includeNodeName=False, includeNonMandatoryIndices=True,
                                includeInstancedIndices=True, useAlias=False,
                                useFullAttributePath=True, useLongNames=True)
        if '[' in name and not plug.isElement:
            raise ValueError('Nested array attributes are not supported.')
        source = node + '.' + name
        maya_type = self.commands.getAttr(source, type=True)
        # A graph output's own port type, checked next, is the only proof for a type Maya cannot name.
        if not (maya_type in geometry_families(role) if takes_geometry_sources(role)
                else typed_port(expected) or compatible_value_type(maya_type, expected)):
            raise ValueError('{} cannot supply {}.'.format(source, expected))
        if self.commands.nodeType(node) in GRAPH_TYPES and (name not in native_source_names(
                self.commands.vnnCompound(node, '/', listPorts=True, outputPort=True))
                or self.commands.vnnCompound(node, '/', queryPortDataType=name) != expected):
            raise ValueError('Choose a compatible output of the source graph.')
        return source

    def sources(self, preset, output_graphs=None):
        result = {}
        for role in preset['sources']:
            if usd_object_role(role) or usd_attribute_role(role) or file_role(role):
                result[role['id']] = {}  # A USD prim or a file is something the artist names, not a scene object.
                continue
            shape_type = None if value_role(role) else role['nodes'].get('shape')
            flags = {} if value_role(role) else {'type': shape_type or role['nodes']['transform']}
            if render_settings_role(role):
                nodes = ['defaultResolution'] if self.commands.objExists('defaultResolution') else []
            elif role.get('provider') == 'bifrost':
                nodes = []
                graphs = output_graphs if output_graphs is not None else [graph for graph_type in GRAPH_TYPES
                    for graph in query_list(self.commands.ls(long=True, type=graph_type))]
                for graph in dict.fromkeys(graphs):
                    try:
                        root_nodes = native_source_names(self.commands.vnnCompound(graph, '/', listNodes=True))
                    except (RuntimeError, ValueError):
                        continue
                    for node in root_nodes:
                        node = '/' + node.lstrip('/')
                        for mapping in preset['mappings']:
                            if mapping['source'] == role['id']:
                                nodes.append(output_choice(graph, node, mapping['attribute']))
            elif value_role(role) and (geometry_families(role) if takes_geometry_sources(role) else role.get('node_types')):
                node_types = geometry_families(role) if takes_geometry_sources(role) else role['node_types']
                nodes = [path for node_type in node_types
                         for node in query_list(self.commands.ls(long=True, type=node_type))
                         for path in query_list(self.commands.ls(node, long=True, allPaths=True))]
                if len(node_types) > 1:
                    order = {path: index for index, path in enumerate(query_list(
                        self.commands.ls(long=True, dag=True, allPaths=True)))}
                    nodes.sort(key=lambda path: order.get(path, len(order)))
            else:
                nodes = query_list(self.commands.ls(long=True, dag=True, allPaths=True, **flags))
            # Maya's DAG traversal follows scene hierarchy; keep its order while deduplicating.
            paths = dict.fromkeys(node.rsplit('|', 1)[0] if shape_type else node for node in nodes)
            choices = {}
            for path in paths:
                try:
                    choices[path] = {plug_key(m): self.source_plug(role, path, m) for m in preset['mappings']
                                     if m['source'] == role['id']}
                except (RuntimeError, ValueError):
                    continue
            result[role['id']] = choices
        return result

    @staticmethod
    def picked_plugs(preset, role, path):
        """A picked file or USD prim feeds each of its role's inputs as itself."""
        return {plug_key(mapping): path for mapping in preset['mappings'] if mapping['source'] == role['id']}

    def usd_mesh_identity(self, preset, role, path, facts, check):
        """A picked USD mesh prim: the reader's check of it, and for an ordered list the layer revision that produced
        the check, so a later publication invalidates the pick."""
        identity = {'check': check}
        if role.get('element_layout'):
            identity['revision'] = facts['layer_revision']
        identity['plugs'] = self.picked_plugs(preset, role, path)
        return identity

    def source_identity(self, preset, role, path, plugs=None):
        """A transient selection guard, including shape replacement and instance plugs. plugs, when given, are the ones
        discovery has just resolved for this Maya object or Bifrost output; Use selection never passes them."""
        if geometry_role(role) and (file_address(path) or usd_address(path)) and maps_mesh_slot(preset, role):
            raise ValueError('Choose a Maya mesh for the named array slot.')
        if usd_attribute_role(role):
            return self.usd_attribute_identity(role, path)
        if role.get('element_layout') and usd_stage_address(path):
            raise ValueError('Choose a Mesh prim from a saved USD file with Add from USD file…')
        if role.get('element_layout') and file_address(path):
            raise ValueError('Select a single geometry element for each list entry.')
        if file_role(role) or takes_geometry_sources(role) and file_address(path):
            mapping = next(mapping for mapping in preset['mappings'] if mapping['source'] == role['id'])
            return {'file': self.file_check(role, mapping, path), 'plugs': self.picked_plugs(preset, role, path)}
        if path_role(preset, role) and file_address(path):
            return {'path': path_check(path), 'plugs': self.picked_plugs(preset, role, path)}
        if takes_geometry_sources(role) and usd_address(path):
            filename, prim = usd_address(path) or (None, None)
            if filename is None:
                raise ValueError('Choose a USD file and prim.')
            if 'mesh' not in geometry_families(role):
                raise ValueError('The USD reader delivers meshes, and this input takes curves.')
            mapping = next(mapping for mapping in preset['mappings'] if mapping['source'] == role['id'])
            facts = self.stock_usd_facts(filename)
            check = stock_usd_selection(facts, prim, 'Object' if role.get('element_layout') else mapping['port_type'])
            return self.usd_mesh_identity(preset, role, path, facts, check)
        pick = usd_pick(path) if takes_usd_object(role) else None
        if pick:
            if role.get('usd', {}).get('file_only') and pick['kind'] != 'file':
                raise ValueError('Choose a saved USD file and Camera prim; live Outliner bindings are not used for this role.')
            options = {'file_only': True} if role.get('usd', {}).get('file_only') else {}
            return {'usd': self.usd_pick_check(pick, usd_object_type(role), render_settings=render_settings_role(role), **options), 'plugs': {}}
        if usd_object_role(role):
            raise ValueError('Choose a USD prim for ' + role['label'] + '.')
        if collection_role(role) and isinstance(path, (list, tuple)):
            if role.get('element_layout') and any(not isinstance(item, str) or not item for item in path):
                raise ValueError('Each geometry list entry needs one shape or Mesh prim.')
            identities = [self.source_identity(preset, role, item) for item in path]
            if role.get('contribution') == 'array' and len(identities) > 1:
                raise ValueError('Select one whole-array output or confirm an empty array.')
            return {'occurrences': identities, 'plugs': {
                plug_key(mapping): (identities[0]['plugs'][plug_key(mapping)] if identities and role.get('contribution') == 'array'
                                    else tuple(identity['plugs'][plug_key(mapping)] for identity in identities))
                for mapping in preset['mappings'] if mapping['source'] == role['id']}}
        nodes = self.source_nodes(role, path)
        identities = {}
        for part, node in nodes.items():
            identities[part] = (node, self.node_uuid(node))
        plugs = dict(plugs) if plugs is not None else {plug_key(mapping): self.source_plug(role, path, mapping)
                                                       for mapping in preset['mappings'] if mapping['source'] == role['id']}
        result = {'nodes': identities, 'plugs': plugs}
        address = output_address(path)
        if address:
            result['output'] = output_signature(self.commands, *address)
        elif value_role(role) and self.commands.nodeType(path) in GRAPH_TYPES:
            result['outputs'] = tuple((mapping['attribute'], self.commands.vnnCompound(
                path, '/', queryPortDataType=mapping['attribute'])) for mapping in preset['mappings']
                if mapping['source'] == role['id'])
        return result

    def node_uuid(self, path):
        uuids = query_list(self.commands.ls(path, uuid=True))
        if len(uuids) != 1 or not isinstance(uuids[0], str) or not uuids[0].strip():
            raise ValueError('The object identity is unavailable: ' + path)
        return uuids[0]

    def graph_lifetime(self, graph):
        """A Maya node recreated by opening a file can retain its saved UUID."""
        if self.commands is not cmds:
            return self.node_uuid(graph)
        from maya.api import OpenMaya as om
        selection = om.MSelectionList()
        selection.add(graph)
        node = selection.getDependNode(0)
        handle, lifetime = self._graph_handles.get(graph, (None, None))
        if handle is not None and handle.isValid() and handle.object() == node:
            return lifetime
        self._graph_lifetime += 1
        self._graph_handles[graph] = (om.MObjectHandle(node), self._graph_lifetime)
        return self._graph_lifetime

    def graph_ports(self, graph, inspection=None, boundary_only=False, retain_type_errors=False):
        c = self.commands
        consumers = {} if boundary_only else compound_graph_consumers(inspection if inspection is not None else
                                             inspect_compound_inputs(c, graph, include_node_inputs=True))
        result = {}
        for port in query_list(c.vnnCompound(graph, '/', listPorts=True, inputPort=True)):
            plug = graph + '.' + port
            pairs = query_list(c.listConnections(plug, source=True, destination=False, plugs=True,
                connections=True, fullNodeName=True, skipConversionNodes=False))
            # listConnections can omit matrix array indices; query each destination's exact source.
            external = [(c.connectionInfo(destination, sourceFromDestination=True), destination) for destination in pairs[::2]]
            visible = set() if boundary_only else {'/' + peer.lstrip('/') for peer in query_list(
                c.vnnCompound(graph, '/', listNodes=True, connectedTo=port))}
            try:
                data_type = c.vnnCompound(graph, '/', queryPortDataType=port)
                type_error = None
            except RuntimeError as error:
                if not retain_type_errors:
                    raise
                data_type, type_error = None, 'Cannot inspect graph input {}: {}'.format(port, error)
            result[port] = {'type': data_type,
                'consumers': tuple(sorted(visible | consumers.get(port, set()))),
                'external': tuple(sorted(source for source, destination in external if source)),
                'external_pairs': tuple(sorted((source, destination) for source, destination in external if source)),
                'direct': len(pairs) % 2 == 0 and all(destination == plug for destination in pairs[::2])}
            if type_error:
                result[port]['type_error'] = type_error
            if array_element_type(result[port]['type']) or result[port]['type'] == OBJECT_ARRAY:
                try:
                    result[port]['array_sources'] = matrix_array_bindings(c, graph, port)
                except (RuntimeError, ValueError):
                    # One curve imports onto the bare plug, whatever the port type.
                    result[port]['array_sources'] = (result[port]['external'] if result[port]['type'] == OBJECT_ARRAY
                        and result[port]['direct'] and len(result[port]['external']) == 1 else None)
            elif result[port]['type'] == 'Object':
                # Curves merged into one Object bind by element; a bare plug holds at most one.
                try:
                    result[port]['array_sources'] = (result[port]['external'] if result[port]['direct']
                                                     else matrix_array_bindings(c, graph, port))
                except (RuntimeError, ValueError):
                    result[port]['array_sources'] = None
        return result

    def writable(self, graph):
        c = self.commands
        return not (c.referenceQuery(graph, isNodeReferenced=True)
                    or any(query_list(c.lockNode(graph, query=True, lock=True))))

    def mesh_input_request(self, graph, name, paths, port_type='Object', input_node=None, settings=None):
        """Prepare a port in an explicit existing grouping, or the sole populated input grouping."""
        return self._native_input_request(graph, name, paths, port_type, 'mesh', input_node, settings)

    def curve_input_request(self, graph, name, paths, port_type='Object', input_node=None, settings=None):
        """Keep merged-curve Object semantics separate from Object-array representation."""
        request = self._native_input_request(graph, name, paths, port_type, 'nurbsCurve', input_node, settings)
        return dict(request, sampling_settings='unavailable')

    def _native_group_snapshot(self, graph, node, ports=None):
        c = self.commands
        roots = {'/' + name.lstrip('/') for name in query_list(c.vnnCompound(graph, '/', listNodes=True))}
        if (not isinstance(node, str) or node.count('/') != 1 or not node.startswith('/') or node not in roots
                or c.vnnNode(graph, node, queryTypeName=True) != ''
                or query_list(c.vnnNode(graph, node, listPorts=True, inputPort=True))):
            raise ValueError('Choose an existing root input grouping.')
        outputs = query_list(c.vnnNode(graph, node, listPorts=True, outputPort=True))
        ports = self.graph_ports(graph) if ports is None else ports
        if (len(outputs) != len(set(outputs)) or any(port not in ports
                or c.vnnNode(graph, node, queryPortDataType=port) != ports[port]['type'] for port in outputs)):
            raise ValueError('The selected grouping has no consistent graph-input boundary.')
        return {'outputs': outputs, 'ports': {port: deepcopy(ports[port]) for port in outputs},
                'peers': {port: tuple(sorted(query_list(c.vnnNode(
                    graph, node, listConnectedNodes=True, connectedTo=port)))) for port in outputs}}

    def _native_input_group(self, graph, node=None):
        if node is not None:
            return node, self._native_group_snapshot(graph, node)
        c, candidates = self.commands, []
        ports = self.graph_ports(graph)
        for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            candidate = '/' + name.lstrip('/')
            if (c.vnnNode(graph, candidate, queryTypeName=True) != ''
                    or query_list(c.vnnNode(graph, candidate, listPorts=True, inputPort=True))
                    or not query_list(c.vnnNode(graph, candidate, listPorts=True, outputPort=True))):
                continue
            candidates.append((candidate, self._native_group_snapshot(graph, candidate, ports)))
        if len(candidates) != 1:
            raise ValueError('Choose the intended existing input grouping; no unique populated grouping is available.')
        return candidates[0]

    def _native_input_request(self, graph, name, paths, port_type, source_type, input_node=None, settings=None):
        options = (native_curve_port_options if source_type == 'nurbsCurve' else native_mesh_port_options)(
            port_type, paths, settings)
        c = self.commands
        scene_name = c.file(query=True, sceneName=True)
        if not isinstance(scene_name, str):
            raise ValueError('The native input scene identity is unavailable.')
        if (not isinstance(graph, str) or not graph.startswith('|') or re.search(r'[\s*?\[\]]', graph)
                or c.ls(graph, long=True, allPaths=True) != [graph]
                or c.nodeType(graph) != 'bifrostGraphShape' or not self.writable(graph)):
            raise ValueError('Choose one writable Bifrost graph shape for native geometry import.')
        if c.vnnChangeBracket(graph) is not False:
            raise ValueError('Close the existing graph edit before preparing a native geometry import.')
        if not isinstance(name, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', name):
            raise ValueError('The native geometry input needs an exact port name.')
        sources = []
        for path in paths:
            if c.ls(path, long=True, allPaths=True) != [path] or c.nodeType(path) != source_type:
                raise ValueError('Choose an unambiguous ' + source_type + ' shape: ' + path)
            sources.append({'path': path, 'uuid': self.node_uuid(path)})
        request = {'graph': graph, 'graph_uuid': self.node_uuid(graph), 'scene_name': scene_name,
                   'name': name, 'port_type': port_type, 'sources': sources, 'options': options,
                   'settings': deepcopy(settings or {})}
        node, snapshot = self._native_input_group(graph, input_node)
        request.update(input_node=node, group_before=snapshot)
        self._native_creation_guard(request, source_type)
        return request

    def _native_identity_guard(self, request, source_type=None, bracket_open=False):
        c, graph = self.commands, request['graph']
        if (c.file(query=True, sceneName=True) != request['scene_name']
                or c.ls(graph, long=True, allPaths=True) != [graph]
                or c.nodeType(graph) != 'bifrostGraphShape' or self.node_uuid(graph) != request['graph_uuid']
                or not self.writable(graph) or c.vnnChangeBracket(graph) is not bracket_open):
            raise RuntimeError('The native input scene, graph or edit ownership changed; preserve it.')
        if source_type is not None:
            for source in request['sources']:
                if (c.ls(source['path'], long=True, allPaths=True) != [source['path']]
                        or c.nodeType(source['path']) != source_type or self.node_uuid(source['path']) != source['uuid']):
                    raise RuntimeError('A native source identity changed before the input edit.')

    def _native_creation_guard(self, request, source_type, bracket_open=False):
        """Identity and a free port name. The grouping is compared once, when _create_native_input refreshes the request;
        nothing else runs between that read and the write."""
        self._native_identity_guard(request, source_type, bracket_open)
        c, graph, name = self.commands, request['graph'], request['name']
        if name in query_list(c.vnnCompound(graph, '/', listPorts=True)) or c.objExists(graph + '.' + name):
            raise ValueError('The native geometry input name is already occupied: ' + name)

    @contextmanager
    def graph_edit(self, graph, identity, expected_scene=None):
        """Settle each edit; close only the bracket in the same recorded scene/graph."""
        c = self.commands
        def identity_matches():
            return (self.node_uuid(graph) == identity
                    and (expected_scene is None or c.file(query=True, sceneName=True) == expected_scene))
        if not identity_matches() or c.vnnChangeBracket(graph) is not False:
            raise ValueError('The graph identity or edit bracket changed before native mesh import.')
        try:
            c.vnnChangeBracket(graph, open=True)
            if c.vnnChangeBracket(graph) is not True:
                raise RuntimeError('The native mesh edit bracket did not open.')
            yield
        finally:
            if not identity_matches():
                raise RuntimeError('Scene or graph identity changed during native import; preserve its current bracket.')
            if c.vnnChangeBracket(graph) is True:
                c.vnnChangeBracket(graph, close=True)
            if c.vnnChangeBracket(graph) is not False:
                raise RuntimeError('The native mesh edit bracket did not close; preserve the graph.')

    def create_mesh_input(self, request, journal):
        return self._create_native_input(request, journal, 'mesh')

    def create_curve_input(self, request, journal):
        return self._create_native_input(request, journal, 'nurbsCurve')

    def _create_native_input(self, request, journal, source_type):
        """Create one journal-owned port without creating or taking ownership of its grouping."""
        if not isinstance(journal, list):
            raise ValueError('Native geometry creation requires the operation journal.')
        request = deepcopy(request)
        c, graph = self.commands, request['graph']
        prepare = self.curve_input_request if source_type == 'nurbsCurve' else self.mesh_input_request
        refreshed = prepare(graph, request['name'], [s['path'] for s in request['sources']], request['port_type'],
                            request['input_node'], request['settings'])
        # Ports this operation already created in the grouping are expected; anything else is drift.
        own = {entry[1]['request']['name'] for entry in journal
               if entry[0] in ('delete_mesh_input', 'delete_curve_input') and entry[1]['request']['graph'] == graph}
        own.update(entry[2] for entry in journal if entry[0] == 'delete_port' and entry[1] == graph)
        own -= set(request['group_before']['outputs'])
        expected = deepcopy(refreshed)
        expected['group_before']['outputs'] = [port for port in expected['group_before']['outputs'] if port not in own]
        for field in ('ports', 'peers'):
            expected['group_before'][field] = {port: value for port, value in expected['group_before'][field].items()
                                               if port not in own}
        if expected != request:
            raise ValueError('The native sources, graph or input grouping changed since preparation.')
        request = refreshed
        owned = {'request': request, 'node': request['input_node'], 'creation_attempted': False, 'verified': False,
                 'new_group': any(action[0] == 'remove_input_group' and action[1]['graph'] == graph
                                  and '/' + action[1]['name'] == request['input_node'] for action in journal)}
        # One path makes an Object port whatever type was asked for, with no multi plug to index.
        single_array = request['port_type'] == OBJECT_ARRAY and len(request['sources']) == 1
        initial_type = 'Object' if source_type == 'nurbsCurve' and not single_array else request['port_type']
        if initial_type != request['port_type']:
            owned['initial_type'] = initial_type
        journal.append(('delete_curve_input' if source_type == 'nurbsCurve' else 'delete_mesh_input', owned))
        with self.graph_edit(graph, request['graph_uuid'], request['scene_name']):
            self._native_creation_guard(request, source_type, bracket_open=True)
            owned['creation_attempted'] = True
            c.vnnNode(graph, owned['node'], createOutputPort=[request['name'], initial_type],
                      portOptions=native_port_options('', request['settings']) if single_array else request['options'])
        if single_array:
            source = request['sources'][0]['path'] + '.' + GEOMETRY_ATTRIBUTES[source_type]
            c.connectAttr(source, graph + '.' + request['name'] + '[0]', force=False)
            c.bifrostGraph(graph, setInputByPathFlag=[request['name'], 'path', native_path_value((source,))])
        self._native_identity_guard(request, source_type)
        if initial_type != request['port_type']:
            self._finish_curve_input_type(owned)
        # One grouping read after the writes: the new port is exactly ours, and every other port is as prepared.
        group = self._native_group_snapshot(graph, owned['node'])
        self._native_other_ports_unchanged(owned, group)
        observed, _ = self._native_owned_port(owned, source_type, complete=True, group=group)
        owned['verified'] = True
        return {'node': owned['node'], 'port': request['name'], 'type': request['port_type'], 'provenance': observed}

    def _native_other_ports_unchanged(self, owned, group):
        """Every port of the grouping but the new one matches the prepared snapshot; `group` is a fresh read."""
        request = owned['request']
        state = deepcopy(group)
        state['outputs'] = [port for port in state['outputs'] if port != request['name']]
        state['ports'].pop(request['name'], None)
        state['peers'].pop(request['name'], None)
        if state != request['group_before']:
            raise RuntimeError('Another port in the input grouping changed; preserve that change.')

    def _native_owned_port(self, owned, source_type, complete=False, bracket_open=False, group=None):
        """Require the exact new port and its unshared source bindings before changing or removing it. `group` is a
        grouping snapshot the caller read since the last edit."""
        request, node = owned['request'], owned['node']
        self._native_identity_guard(request, bracket_open=bracket_open)
        if node != request['input_node'] or not owned['creation_attempted']:
            raise RuntimeError('Native port ownership is unresolved; preserve it.')
        c, graph, name = self.commands, request['graph'], request['name']
        group = self._native_group_snapshot(graph, node) if group is None else group
        if name not in group['outputs']:
            raise RuntimeError('The new native port moved to another grouping; preserve it.')
        # Public input aliases are global: another grouping must not claim this port.
        for root in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            other = '/' + root.lstrip('/')
            if (other != node and c.vnnNode(graph, other, queryTypeName=True) == ''
                    and name in query_list(c.vnnNode(graph, other, listPorts=True, outputPort=True))):
                raise RuntimeError('The new native input has ambiguous grouping ownership.')
        state = group['ports'][name]
        allowed_types = {request['port_type']}
        if not owned['verified'] and not complete and owned.get('initial_type'):
            allowed_types.add(owned['initial_type'])
        if (state['type'] not in allowed_types or state['consumers'] or group['peers'][name]
                or query_list(c.listConnections(graph + '.' + name, source=False, destination=True, plugs=True))):
            raise RuntimeError('The new native input is shared or its type changed; preserve it.')
        observed = native_input_provenance(c, graph, name, state['type'], (source_type,))
        actual = [(s.get('element_index'), s.get('path'), s.get('uuid')) for s in observed['bindings']]
        expected = native_import_bindings(dict(request, port_type=state['type']), source_type)
        exact = complete or owned['verified'] or state['type'] == owned.get('initial_type')
        if (observed['state'] not in ('observed', 'unconnected')
                or any(item not in expected for item in actual)
                or (exact and sorted(actual, key=str) != sorted(expected, key=str))):
            raise RuntimeError('The new native input bindings changed; preserve them.')
        return observed, group

    def _finish_curve_input_type(self, owned):
        """Widen a new curve import from its initial Object type. The port is read back inside the bracket, just before
        the write, because a port that became shared there would keep the wider type."""
        request = owned['request']
        with self.graph_edit(request['graph'], request['graph_uuid'], request['scene_name']):
            self._native_identity_guard(request, 'nurbsCurve', bracket_open=True)
            _, group = self._native_owned_port(owned, 'nurbsCurve', bracket_open=True)
            if group['ports'][request['name']]['type'] != 'Object':
                raise RuntimeError('The new curve import no longer has its initial Object type.')
            self._native_other_ports_unchanged(owned, group)
            self.commands.vnnNode(request['graph'], owned['node'], setPortDataType=[request['name'], 'array<Object>'])

    def delete_mesh_input(self, owned):
        return self._delete_native_input(owned, 'mesh')

    def delete_curve_input(self, owned):
        return self._delete_native_input(owned, 'nurbsCurve')

    def _delete_native_input(self, owned, source_type):
        """Remove only the new unshared port. Its existing grouping and other ports are never deleted."""
        request, node = owned['request'], owned['node']
        c, graph, name = self.commands, request['graph'], request['name']
        self._native_identity_guard(request)
        ports = query_list(c.vnnCompound(graph, '/', listPorts=True))
        if name not in ports and not c.objExists(graph + '.' + name):
            return
        _, before = self._native_owned_port(owned, source_type)
        before['outputs'] = [port for port in before['outputs'] if port != name]
        before['ports'].pop(name)
        before['peers'].pop(name)
        with self.graph_edit(graph, request['graph_uuid'], request['scene_name']):
            self._native_owned_port(owned, source_type, bracket_open=True)
            c.vnnCompound(graph, '/', deletePort=name)
        if name in query_list(c.vnnCompound(graph, '/', listPorts=True)) or c.objExists(graph + '.' + name):
            raise RuntimeError('Bifrost did not remove the new native input port.')
        if owned.get('new_group') and not before['outputs'] and node[1:] not in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            return
        if self._native_group_snapshot(graph, node) != before:
            raise RuntimeError('The other input ports changed during recovery; preserve the current grouping.')

    def create_input_group(self, graph, preferred, journal, check_intent=None, source_group=None):
        """Journal Maya's allocated I/O node, including a command that raises after creating or renaming it."""
        c, identity = self.commands, self.node_uuid(graph)
        def roots():
            return set(query_list(c.vnnCompound(graph, '/', listNodes=True)))
        if check_intent is not None: check_intent()
        if source_group is not None:
            for action in journal:
                if action[0] == 'remove_input_group' and action[1]['graph'] == graph and action[1].get('source_group') == source_group:
                    return '/' + action[1]['name']
        before = roots()
        owned = {'graph': graph, 'identity': identity, 'scene': c.file(query=True, sceneName=True), 'source_group': source_group}
        attempted = False
        try:
            with self.graph_edit(graph, identity, owned['scene']):
                attempted = True
                c.vnnCompound(graph, '/', addIONode=True)
        finally:
            added = roots() - before
            if attempted and len(added) == 1 and re.fullmatch(r'input\d*', next(iter(added))):
                owned['name'], = added
                journal.append(('remove_input_group', owned))
        if 'name' not in owned:
            raise RuntimeError('Cannot identify the newly allocated graph input grouping.')
        name = owned['name']
        if preferred:
            stem = re.sub(r'[^A-Za-z0-9_]', '_', preferred)
            if not re.match(r'[A-Za-z_]', stem):
                stem = '_' + stem
            desired, suffix = stem, 0
            global_names = {graph.rsplit('|', 1)[-1], c.vnnNode(graph, '/', queryTypeName=True).rsplit(',', 1)[-1]}
            while desired in before or desired in global_names:
                suffix += 1
                desired = stem + str(suffix)
            if desired != name:
                if check_intent is not None: check_intent()
                try:
                    with self.graph_edit(graph, identity, owned['scene']):
                        c.vnnCompound(graph, '/', renameNode=[name, desired])
                finally:
                    if roots() - before == {desired}:
                        owned['name'] = desired
                if owned['name'] != desired:
                    raise RuntimeError('The new input grouping did not retain its requested name.')
        return '/' + owned['name']

    def remove_input_group(self, owned):
        c, graph, name = self.commands, owned['graph'], owned['name']
        if self.node_uuid(graph) != owned['identity'] or c.file(query=True, sceneName=True) != owned['scene']:
            raise ValueError('The graph containing the new input grouping changed.')
        if name not in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            return
        if self._native_group_snapshot(graph, '/' + name)['outputs']:
            raise ValueError('The new input grouping gained another port. Preserve ' + name)
        with self.graph_edit(graph, owned['identity'], owned['scene']):
            if query_list(c.vnnNode(graph, '/' + name, listPorts=True)):
                raise ValueError('Preserve the new input grouping with added ports: ' + name)
            c.vnnCompound(graph, '/', removeNode=name)
        if name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            raise RuntimeError('The new input grouping could not be removed: ' + name)

    def grouped_geometry_import(self, graph, sources, family, kind, settings, journal, name=None, check_intent=None):
        paths = [path for path, _ in sources]
        def verify_shapes():
            if any(self.node_uuid(path) != uuid for path, uuid in sources):
                raise ValueError('A selected Maya shape was replaced before its native input was bound.')
        verify_shapes()
        options = native_mesh_port_options if family == 'mesh' else native_curve_port_options
        options(kind, paths, settings)
        stem = 'mesh' if family == 'mesh' else 'strands'
        name = name or numbered_input_name(self.commands, graph, stem)
        preferred = paths[0].rsplit('|', 1)[-1] if len(paths) == 1 else 'Input_by_Path'
        group = self.create_input_group(graph, preferred, journal, check_intent)
        if check_intent is not None: check_intent()
        verify_shapes()
        prepare = self.mesh_input_request if family == 'mesh' else self.curve_input_request
        request = prepare(graph, name, paths, kind, group, settings)
        self._create_native_input(request, journal, family)
        return '.' + name

    def input_group(self, graph, ports, geometry=False):
        """Choose an input I/O group; only geometry joins another group's geometry import."""
        c, populated, empty, shared = self.commands, [], [], None
        for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            node = '/' + name.lstrip('/')
            if c.vnnNode(graph, node, queryTypeName=True):
                continue
            if query_list(c.vnnNode(graph, node, listPorts=True, inputPort=True)):
                continue  # An output group receives ports from inside the graph.
            outputs = query_list(c.vnnNode(graph, node, listPorts=True, outputPort=True))
            if any(port not in ports for port in outputs):
                continue
            if not geometry and any(ports[port]['type'] in ('Object', OBJECT_ARRAY) for port in outputs):
                shared = node if node == '/input' else shared
                continue
            if node == '/input':
                return node
            (populated if outputs else empty).append(node)
        if populated:
            return sorted(populated)[0]
        if len(empty) == 1:
            return empty[0]
        if shared:
            return shared  # The default grouping holds a mixed preset's values beside its imports.
        raise ValueError('Cannot identify an ordinary input group in {}. Add an input group named input, '
                         'or add a value port to the input group you want to use, then retry.'.format(graph))

    def string_value(self, graph, name):
        """A string graph input's value; Maya reports an unset one as None."""
        return self.commands.getAttr(graph + '.' + name) or ''

    def has_source(self, graph, name, state, source):
        if isinstance(source, tuple):
            observed = state.get('array_sources') if state else None
            if observed is None or len(observed) != len(source):
                return False
            root = graph + '.' + name
            return all(self.commands.isConnected(plug, root if state['direct'] else root + '[{}]'.format(index))
                       for index, plug in enumerate(source))
        return bool(state and state['direct'] and len(state['external']) == 1
                    and (state['external'] == (source,) or self.commands.objExists(source)
                         and self.commands.isConnected(source, graph + '.' + name)))

    def assign_inputs(self, graph, ports, requests, scope=(), reserved=()):
        """Assign the whole edit scope before changing either layer of wiring."""
        scope = set(scope) | {item['endpoint'] for item in requests}
        scope.update(part['endpoint'] for item in requests
                     for part in (item.get('array_route') or {}).get('contributions', []))
        occupied = set(query_list(self.commands.vnnCompound(graph, '/', listPorts=True)))
        preferred, assigned, claims = {}, {}, {}

        def value(item):
            return item['source'], item['port_type'], tuple(sorted((item.get('settings') or {}).items()))

        def matches(name, item):
            if item.get('path') is not None:  # A picked file: the input holds its path, with nothing in Maya feeding it.
                state = ports.get(name)
                return bool(state and state['type'] == 'string' and not state['external']
                            and self.string_value(graph, name) == item['path'])
            return self.has_source(graph, name, ports.get(name), item['source'])

        for item in requests:
            preferred.setdefault(item['graph_port'], set()).add(value(item))

        def available(name, item):
            if name in reserved or name in claims and claims[name] != value(item):
                return False
            state = ports.get(name)
            if state is None:
                return name not in occupied and not self.commands.objExists(graph + '.' + name)
            if (item.get('value_input') and not item['matrix_paths']
                    and state['type'] in ('Math::float4x4', 'Math::double4x4', MATRIX_ARRAY, 'array<Math::double4x4>')
                    and 'path' in native_stored_settings(self.commands, graph, name) and not matches(name, item)):
                return False  # Preserve the by-path matrix import when the requested value needs a different recipe.
            child_consumer = any(endpoint.count('.') > 1 for endpoint in state['consumers'])
            if state['type'] in ('Object', OBJECT_ARRAY) and item.get('settings') and native_setting_changes(
                    self.commands, graph, name, item['settings']):
                # Converting a plain port deletes its wires. Changing a shared import affects outside consumers.
                if (('slot_index' in item or child_consumer) and not native_stored_settings(self.commands, graph, name)
                        or set(state['consumers']) - scope or
                        query_list(self.commands.listConnections(graph + '.' + name, source=False, destination=True, plugs=True))):
                    return False
            if query_list(self.commands.listConnections(graph + '.' + name, source=False, destination=True, plugs=True)) and not matches(name, item):
                return False
            if item.get('path') is not None:  # Its Maya wire comes off, so only this edit may read it.
                return state['type'] == 'string' and (not (set(state['consumers']) - scope) or matches(name, item))
            if array_element_type(state['type']) and state.get('array_sources') is None and not (
                    isinstance(item['source'], str) and state['direct'] and len(state['external_pairs']) == 1
                    and state['external_pairs'][0][1] == graph + '.' + name):
                return False
            return (state['type'] == item['port_type']
                    and (not isinstance(item['source'], tuple) or state.get('array_sources') is not None)
                    and (not (set(state['consumers']) - scope)
                         or self.has_source(graph, name, state, item['source'])))

        def claim(item, name):
            assigned[item['endpoint']] = name
            claims[name] = value(item)

        # Preserve good aliases, except names reserved for another mapped value.
        for item in requests:
            name = item['current']
            if (name and available(name, item) and matches(name, item)
                    and (name not in preferred or preferred[name] == {value(item)})):
                claim(item, name)
        for item in requests:
            name = item['graph_port']
            if item['endpoint'] not in assigned and name in ports and available(name, item):
                claim(item, name)

        def fill(candidates):
            for item in requests:
                if item['endpoint'] not in assigned:
                    name = next((name for name in candidates(item) if available(name, item)), None)
                    if name is not None:
                        claim(item, name)

        fill(lambda item: [name for name in sorted(ports) if matches(name, item)])
        fill(lambda item: [item['current']] if item['current'] else [])
        local = sorted(name for name, state in ports.items() if set(state['consumers']) & scope)
        fill(lambda item: local)
        for item in requests:
            if item['endpoint'] in assigned:
                continue
            name = next((name for name in claims if claims[name] == value(item)), item['graph_port'])
            compound = item['endpoint'].rsplit('.', 1)[0].lstrip('/')
            base = re.sub(r'\W', '_', compound + '_' + name)
            index = 1
            while not available(name, item):
                name = base + ('_' + str(index) if index > 1 else '')
                index += 1
            claim(item, name)
        return assigned

    def target(self, preset, graph, compound, ports, sources, chosen=False, inspection=None):
        # One target's row: each role's status, sources and wiring, or None when the preset does not fit this node.
        c = self.commands
        graph_target = preset['target']['kind'] == 'graph'
        query = c.vnnCompound if graph_target else c.vnnNode
        referenced = False if graph_target else input_target_reference(c, graph, compound)
        identity = c.vnnNode(graph, compound, queryTypeName=True)
        automatic = bool(referenced and preset['target']['type_name'] and preset['target']['type_name'] == identity)
        if referenced and not automatic:
            return None
        available = query_list(query(graph, compound, listPorts=True, inputPort=True))
        array_inputs = {}
        element_roles = {role['id']: role for role in preset['sources'] if role.get('element_layout')}
        if element_roles or any('slot_index' in mapping or array_element_type(mapping['port_type']) for mapping in preset['mappings']):
            if graph_target:
                boundary = inspect_graph_inputs(c, graph)['compounds'][0]
            else:
                inspection = inspection if inspection is not None else inspect_compound_inputs(c, graph, include_node_inputs=True)
                boundary = next((item for item in inspection['compounds'] if item['compound'] == compound), None)
            array_inputs = {item['port']: item for item in boundary['inputs']} if boundary else {}
        inputs = {}
        errors = [state['type_error'] for state in ports.values() if state.get('type_error')]
        contract_status = 'Unavailable' if errors else None
        for mapping in preset['mappings']:
            name, endpoint = mapping['port'], compound + '.' + mapping['port']
            if 'slot_index' in mapping:
                parent, child = name.split('.')
                layout, source, kind = (), None, None
                try:
                    layout = self.mesh_slot_layout(array_inputs.get(parent))
                    for slot, kind, wire in layout:
                        if slot == child:
                            if wire is not None and kind != 'Object':
                                raise ValueError('The named slot requires one Object.')
                            source = wire
                            break
                    else:
                        kind = None  # Missing slots can be appended in their captured order.
                except ValueError as error:
                    contract_status = 'Mapping changed'
                    errors.append('{}: {}'.format(endpoint, error))
                exposure = source[1:] if source and source.startswith('.') else None
                inputs[name] = {'type': kind, 'exposure': exposure, 'incoming': source,
                                'route': deepcopy(ports.get(exposure)), 'slot_layout': layout}
                continue
            try:
                data_type = query(graph, compound, queryPortDataType=name) if name in available else None
            except RuntimeError as error:
                data_type = None
                errors.append('Cannot inspect {}: {}'.format(endpoint, error))
            if name not in available:
                contract_status = 'Mapping changed'
                errors.append('Update the Maya wiring and redefine this preset; input is missing: ' + endpoint)
            elif not isinstance(data_type, str) or not data_type.strip() or graph_target and data_type == 'auto':
                if contract_status is None:
                    contract_status = 'Unavailable'
                errors.append('Cannot verify the current type of {}; expected {}.'.format(endpoint, mapping['port_type']))
            # A matching published compound can infer a different type when connected.
            # Verify its resolved type after applying; keep strict checks for local variants.
            elif not automatic and data_type not in ((mapping['port_type'],) if graph_target else (mapping['port_type'], 'auto')):
                contract_status = 'Mapping changed'
                errors.append('Update the Maya wiring and redefine this preset: {} has type {!r}; expected {}.'.format(
                    endpoint, data_type, mapping['port_type']))
            if graph_target:
                state = ports.get(name)
                inputs[name] = {'type': data_type, 'incoming': '.' + name if state and state['external'] else None,
                                'exposure': name if state else None, 'route': deepcopy(state),
                                'array_route': deepcopy(array_inputs.get(name))}
                continue
            if mapping['source'] in element_roles:
                role = element_roles[mapping['source']]
                try:
                    ordered = self.ordered_geometry_state(graph, array_inputs.get(name), role)
                    exposure = ordered['exposure']
                    inputs[name] = {'type': data_type, 'incoming': ordered['wire'], 'exposure': exposure,
                                    'route': deepcopy(ports.get(exposure)), 'ordered': ordered}
                except (ValueError, RuntimeError) as error:
                    errors.append('{}: {}'.format(endpoint, error))
                    inputs[name] = {'type': data_type, 'incoming': None, 'exposure': None, 'route': None}
                continue
            if array_element_type(mapping['port_type']):
                item = array_inputs.get(name)
                if not item or not item['connections_known'] or item['mode'] in ('unknown', 'ambiguous'):
                    errors.append('Cannot verify value-array input wiring: ' + endpoint)
                if item and item['mode'] == 'fanin' and any(
                        occurrence['type'] not in (array_element_type(mapping['port_type']), mapping['port_type']) or len(occurrence['sources']) != 1
                        for occurrence in item['contributions']):
                    errors.append('Array fan-in children must each have one known compatible connection: ' + endpoint)
                refs = [ref for occurrence in (item or {}).get('contributions', []) for ref in occurrence['sources'] or []]
                exposure = refs[0]['port'] if (len(refs) == 1 and refs[0]['kind'] == 'graph_input'
                                               and refs[0]['type'] == mapping['port_type']) else None
                inputs[name] = {'type': data_type, 'incoming': '.' + exposure if exposure else
                                endpoint if refs else None, 'exposure': exposure,
                                'route': deepcopy(ports.get(exposure)), 'array_route': deepcopy(item)}
                continue
            routes = [port for port, state in ports.items() if endpoint in state['consumers']]
            peers = query_list(c.vnnNode(graph, compound, listConnectedNodes=True, connectedTo=name)) if name in available else []
            if len(routes) > 1 or len(peers) > 1:
                errors.append('Multiple incoming internal routes are unsupported: ' + endpoint)
            exposure = routes[0] if len(routes) == 1 and len(peers) == 1 else None
            incoming = '.' + exposure if exposure else '/' + peers[0].lstrip('/') if len(peers) == 1 else None
            inputs[name] = {'type': data_type, 'incoming': incoming, 'exposure': exposure,
                            'route': deepcopy(ports[exposure]) if exposure else None}
        usd_routes = {}
        reader_routes = {}
        for role in preset['sources']:
            if usd_attribute_role(role):
                mapping = next(m for m in preset['mappings'] if m['source'] == role['id'])
                reader = (self.usd_attribute_route(graph, compound, mapping['port'], mapping['port_type'])
                          if mapping['port'] in available else None)
                if reader and reader['property'] == role['property']:
                    reader_routes[role['id']] = reader
                else:
                    contract_status = 'Mapping changed'
                    errors.append('{} needs a private USD attribute reader for {}. Check its wiring in Bifrost.'.format(
                        compound + '.' + mapping['port'], role['property']))
                continue
            if 'usd' not in role:
                continue
            # An object's USD pair needs its two inputs; the route says what feeds them now.
            present = True
            pair_inputs = [(role['usd']['stage'], USD_STAGE_TYPE), (role['usd']['prim'], 'string')]
            pair_inputs.extend((port, 'string') for port in role['usd'].get('siblings', ()))
            if 'time' in role['usd']:
                pair_inputs.append((role['usd']['time'], 'float'))
            for name, kind in pair_inputs:
                try:
                    data_type = query(graph, compound, queryPortDataType=name) if name in available else None
                except RuntimeError:
                    data_type = None
                if name not in available or not automatic and data_type not in (kind, 'auto'):
                    present = False
                    contract_status = 'Mapping changed'
                    errors.append('Update the Maya wiring and redefine this preset; the USD pair input {} is missing or '
                                  'not {}.'.format(compound + '.' + name, kind))
            if present:
                usd_routes[role['id']] = self.usd_pair_route(graph, compound, role['usd'])
        # Unrelated local compounds are not candidates merely because a preset exists.
        if not automatic and not chosen and errors:
            return None
        rows, roles_by_id = {}, {role['id']: role for role in preset['sources']}
        for role in preset['sources']:
            matches, owners = [], []
            mappings = [m for m in preset['mappings'] if m['source'] == role['id']]
            if usd_attribute_role(role):
                reader = reader_routes.get(role['id'])
                row = {'status': 'Disconnected', 'objects': [], 'source': None}
                if reader and reader['prim']:
                    choice = usd_choice(reader['file'], reader['prim'])
                    try:
                        self.usd_attribute_identity(role, choice)
                        row.update(status='Connected', objects=[choice], source=choice)
                    except (RuntimeError, ValueError, OSError) as error:
                        row.update(status='Partial', objects=[choice], error=str(error))
                rows[role['id']] = row
                continue
            if usd_object_role(role):
                route = usd_routes.get(role['id'])
                rows[role['id']] = {'status': 'Disconnected', 'objects': [], 'source': None}
                if role['usd'].get('optional'):
                    rows[role['id']]['stage_default'] = True
                elif route and route['stage_feed'] and not any(
                        peer_id != role['id'] and roles_by_id[peer_id]['usd']['stage'] == role['usd']['stage']
                        for peer_id in usd_routes):
                    rows[role['id']]['status'] = 'Partial'
                continue
            if takes_geometry_sources(role) or file_role(role):
                rows[role['id']] = self.geometry_source_row(graph, compound, role, mappings, inputs, sources[role['id']], ports)
                continue
            if render_settings_role(role):
                row = self.render_settings_row(graph, mappings, inputs)
                if row is not None:
                    rows[role['id']] = row
                    continue
            row = self.path_row(graph, inputs[mappings[0]['port']]) if path_role(preset, role) else None
            if row is not None:
                rows[role['id']] = row
                continue
            if collection_role(role):
                sequences, observed, selection_observed = [], [], False
                for mapping in mappings:
                    item = inputs[mapping['port']]['array_route']
                    if graph_target and not inputs[mapping['port']]['incoming']:
                        sequences.append(None)
                        continue
                    try:
                        destinations = value_array_route(c, graph, item)
                        sequence, resolved = [], True
                        for destination in destinations:
                            try:
                                found = [path for path, plugs in sources[role['id']].items()
                                         if (plugs[plug_key(mapping)] == destination if output_address(destination) else
                                             not output_address(plugs[plug_key(mapping)]) and c.isConnected(plugs[plug_key(mapping)], destination))]
                            except (RuntimeError, ValueError, TypeError):
                                resolved = False
                                continue
                            observed.extend(found)
                            if len(found) != 1:
                                resolved = False
                            else:
                                sequence.append(found[0])
                        resolved = resolved and item['mode'] != 'empty'
                        selection_observed = selection_observed or resolved
                        sequences.append(sequence if resolved else None)
                    except (RuntimeError, ValueError, TypeError):
                        sequences.append(None)
                source = sequences[0] if sequences and all(value == sequences[0] for value in sequences) else None
                status = 'Partial' if any(inputs[m['port']]['incoming'] for m in mappings) else 'Disconnected'
                if source is not None:
                    status = 'Connected'
                observed = source if source is not None else list(dict.fromkeys(observed))
                rows[role['id']] = {'status': status, 'objects': observed, 'source': source}
                if source is None and selection_observed:
                    rows[role['id']]['selection_observed'] = True
                continue
            if role.get('provider') == 'bifrost':
                candidates = []
                for mapping in mappings:
                    state = inputs[mapping['port']]
                    candidates.append({path for path, plugs in sources[role['id']].items()
                        if output_address(plugs[plug_key(mapping)]) == (graph, *(state['incoming'] or '.').rsplit('.', 1))
                        and state['type'] == mapping['port_type']})
                common = set.intersection(*candidates) if candidates else set()
                source = next(iter(common)) if len(common) == 1 else None
                status = 'Connected' if source else 'Partial' if any(inputs[m['port']]['incoming'] for m in mappings) else 'Disconnected'
                observed = [source] if source else sorted(set.union(*candidates)) if candidates else []
                rows[role['id']] = {'status': status, 'objects': observed, 'source': source}
                continue
            for mapping in mappings:
                state = inputs[mapping['port']]
                candidates = set()
                if (state['exposure'] and state['type'] == mapping['port_type']
                        and state['route']['type'] == mapping['port_type'] and state['route']['direct']
                        and len(state['route']['external']) == 1):
                    destination = graph + '.' + state['exposure']
                    candidates = {path for path, plugs in sources[role['id']].items()
                                  if c.isConnected(plugs[plug_key(mapping)], destination)}
                matches.append(candidates)
                if state['exposure'] and state['route']['direct'] and len(state['route']['external']) == 1:
                    destination = graph + '.' + state['exposure']
                    owners.append(candidates or {path for path, plugs in sources[role['id']].items()
                                                if any(c.isConnected(plug, destination) for plug in plugs.values())})
            found = [items for items in matches if items]
            known = [items for items in owners if items]
            common = set.intersection(*known) if known else set()
            objects = sorted(set.union(*known)) if known else []
            source = next(iter(common)) if len(common) == 1 else None
            status = 'Partial' if any(inputs[m['port']]['incoming'] for m in mappings) else 'Disconnected'
            if len(found) == len(mappings) and source:
                requests = [dict(m, endpoint=compound + '.' + m['port'], source=sources[role['id']][source][plug_key(m)],
                                 current=inputs[m['port']]['exposure']) for m in mappings]
                assigned = self.assign_inputs(graph, ports, requests)
                if all(item['current'] == assigned[item['endpoint']] for item in requests):
                    status = 'Connected'
            rows[role['id']] = {'status': status, 'objects': objects, 'source': source}
        for role_id, route in usd_routes.items():
            if route['prim'] or route.get('stage_note') or route.get('prim_note'):
                rows[role_id] = self.usd_row(roles_by_id[role_id], route)
        if contract_status:
            for row in rows.values():
                row['status'] = contract_status
        for role in preset['sources']:
            if rows[role['id']]['status'] == 'Connected' and typed_source(role) and any(
                    typed_port(mapping['port_type']) for mapping in preset['mappings'] if mapping['source'] == role['id']):
                rows[role['id']]['tier'] = 'typed'
        result = {'key': (graph, compound), 'graph_uuid': self.node_uuid(graph), 'automatic': automatic, 'identity': identity,
                  'referenced': referenced, 'inputs': inputs, 'roles': rows,
                  'error': '\n'.join(errors), 'writable': self.writable(graph)}
        if usd_routes:
            result['usd'] = usd_routes
        if reader_routes:
            result['usd_readers'] = reader_routes
        return result

    def path_row(self, graph, state):
        """A string input holding a picked file's path, with nothing in Maya feeding it: Connected to that file, or Partial
        when the file is gone. None when the input is not set that way, so its Maya wiring decides the row."""
        route = state['route']
        if not state['exposure'] or not route or route['type'] != 'string' or not route['direct'] or route['external']:
            return None
        value = self.string_value(graph, state['exposure'])
        if not value:
            return None
        choice = file_choice(value)
        try:
            path_check(choice)
        except ValueError as error:
            return {'status': 'Partial', 'objects': [choice], 'source': None, 'error': str(error)}
        return {'status': 'Connected', 'objects': [choice], 'source': choice}

    def stock_usd_row(self, graph, compound, mapping, state):
        """The graph's own file and prim name the source; the file says what the reader can do with them."""
        row = {'status': 'Partial' if state['incoming'] else 'Disconnected', 'objects': [], 'source': None}
        route = stock_usd_route(self.commands, graph, compound, mapping['port']) if state['incoming'] else None
        if route is None:
            return row
        choice = usd_choice(route['file'], route['prim'])
        row.update(objects=[choice], source=choice)
        try:
            check = stock_usd_selection(self.stock_usd_facts(route['file']), route['prim'], mapping['port_type'])
        except (OSError, ValueError) as error:
            return dict(row, error=str(error))
        if check['animated'] and route['time'] is None:
            return dict(row, note='The animated USD mesh reader has no frame input. Fix reconnects it to the timeline.')
        if (route['element'] is not None) == (mapping['port_type'] == 'Object'):
            row['status'] = 'Connected'
            if check['topology_changes']:
                row.update(tier='typed', note=STOCK_TOPOLOGY_NOTE)
        return row

    def scene_frame_rate(self):
        """Frames per second for the scene's time unit, as read_Alembic's frame_rate takes it."""
        unit = self.commands.currentUnit(query=True, time=True)
        named = {'game': 15, 'film': 24, 'pal': 25, 'ntsc': 30, 'show': 48, 'palf': 50, 'ntscf': 60}
        rate = named.get(unit)
        if rate is None:
            match = re.fullmatch(r'([0-9.]+)fps', unit or '')
            if not match:
                raise ValueError('The scene time unit has no frame rate the Alembic reader can take: ' + str(unit))
            rate = float(match.group(1))
        return '{:g}'.format(rate)

    def file_check(self, role, mapping, choice):
        """What a picked geometry file feeds an input through: its reader kind and output. An Alembic file is opened
        and must hold what that output carries; a BOB or VDB file is only found, so its payload stays unverified."""
        path = file_address(choice)
        if path is None:
            raise ValueError('Choose a geometry file.')
        kind = file_reader_kind(path)
        allowed = file_readers_for(role)
        if kind not in allowed:
            raise ValueError('This input takes {} files.'.format(' or '.join(
                FILE_READERS[item]['label'] + ' (' + FILE_READERS[item]['extension'] + ')' for item in allowed)))
        if not os.path.isabs(path):
            raise ValueError('Choose a file by its full path: ' + path)
        files = sequence_files(path)
        if not files:
            raise ValueError('The file is missing: ' + path)
        if file_role(role):
            output = role['output']
        elif kind == 'bob':
            output = 'out_objects'
        else:
            families = geometry_families(role)
            output = 'meshes' if families == ['mesh'] else 'strands' if families == ['nurbsCurve'] else None
        verified = kind == 'alembic'
        if verified:
            try:
                schemas = alembic_schemas(path)
            except ImportError:
                verified = False
            except Exception as error:  # Alembic reports a damaged file with its own error type.
                raise ValueError('This Alembic file cannot be read: ' + path) from error
            else:
                if output is None:  # A compound that takes a mesh or a curve: the file decides.
                    output = next((name for name in ('meshes', 'strands') if ALEMBIC_OUTPUTS[name] in schemas), None)
                if output is None or ALEMBIC_OUTPUTS[output] not in schemas:
                    raise ValueError('{} holds no {} for this input.'.format(
                        os.path.basename(path), output or 'meshes or curves'))
        if output is None:
            output = 'meshes'
        return {'reader': kind, 'output': output, 'path': path, 'verified': verified,
                'element': mapping['port_type'] == 'Object'}

    def file_row(self, role, mapping, route):
        """A file reader feeding an input: Connected when its file holds what the input takes, at the Typed tier when
        the reader's payload cannot be read; Partial, with Fix, when the chain needs its output or frame rate set."""
        if not route['file']:
            return {'status': 'Partial', 'objects': [], 'source': None,
                    'error': 'Something other than a file name sets this reader; choose a file again.'}
        choice = file_choice(route['file'])
        try:
            check = self.file_check(role, mapping, choice)
        except (OSError, ValueError) as error:
            return {'status': 'Partial', 'objects': [choice], 'source': None, 'error': str(error)}
        row = {'status': 'Connected', 'objects': [choice], 'source': choice}
        rate = self.scene_frame_rate() if check['reader'] == 'alembic' else None
        if (route['kind'] != check['reader'] or route['output'] != check['output'] or route['time'] is None
                or (route['element'] is not None) != check['element'] or route['shared']
                or (FILE_READERS[route['kind']]['frame'] == 'long') != (route['cast'] is not None)):
            return dict(row, status='Partial', note='This file reader is wired differently from the preset. Fix rewires it.')
        if rate is not None and route['frame_rate'] != rate:
            return dict(row, status='Partial', note='The reader reads at {} frames per second and the scene runs at {}. '
                                                    'Fix sets the scene rate.'.format(route['frame_rate'], rate))
        if not check['verified']:
            row['tier'] = 'typed'
        return row

    def geometry_element_entries(self, graph, part, role):
        """Read one scalar provider, or the indexed shapes of a native array import."""
        refs = part['sources']
        if not refs or len(refs) != 1:
            raise ValueError('Each geometry contribution needs one identifiable source: ' + part['endpoint'])
        ref, = refs
        if ref['kind'] == 'graph_input' or ref.get('input_group_port'):
            port = ref['port']
            kind = ref.get('type') or ref.get('output_type')
            observed = native_input_provenance(self.commands, graph, port, kind, role['node_types'])
            if observed['state'] != 'observed' or kind != part['type']:
                raise ValueError('Cannot preserve the native geometry contribution on ' + port)
            bindings = sorted(observed['bindings'], key=lambda binding: binding['element_index'] or 0)
            if kind == 'Object' and (len(bindings) != 1 or bindings[0]['element_index'] is not None):
                raise ValueError('A merged strands Object needs its own whole-object mapping.')
            settings = native_import_settings(self.commands, graph, port)
            error = ('Import settings differ from the preset.' if role.get('settings') and
                     native_setting_changes(self.commands, graph, port, role['settings']) else '')
            return [{'path': binding['path'], 'uuid': binding['uuid'], 'wire': '.' + port, 'type': kind,
                     'settings': settings, 'error': error} for binding in bindings]
        indexed = native_element_at(self.commands, graph, ref)
        if indexed:
            port, binding = indexed
            if binding['node_type'] not in role['node_types']:
                raise ValueError('The indexed Maya shape has a different geometry type on ' + port)
            settings = native_import_settings(self.commands, graph, port)
            error = 'Import settings differ from the preset.' if role.get('settings') and native_setting_changes(
                self.commands, graph, port, role['settings']) else ''
            return [{'path': binding['path'], 'uuid': binding['uuid'], 'wire': ref['node'] + '.value',
                     'type': 'Object', 'settings': settings, 'error': error}]
        node, port = part['endpoint'].split('.', 1)
        route = (stock_usd_route(self.commands, graph, node, port, allow_shared_element=True)
                 if part['type'] == 'Object' and ref.get('type_name') == STOCK_USD_NODES['element']
                 and role['node_types'] == ['mesh'] else None)
        if not route or not route['element']:
            raise ValueError('Cannot identify the individual shapes feeding ' + part['endpoint']
                             + '. Repair the source chain or disconnect this contribution in Bifrost, then Refresh.')
        path = usd_choice(route['file'], route['prim'])
        try:
            check = stock_usd_selection(self.stock_usd_facts(route['file']), route['prim'], 'Object')
            error = '' if bool(route['time']) == check['animated'] else 'The USD reader frame connection differs.'
        except (OSError, RuntimeError, ValueError) as exc:
            error = str(exc)
        return [{'path': path, 'wire': route['element'] + '.value', 'type': 'Object', 'error': error,
                 'topology_changes': not error and check['topology_changes']}]

    def ordered_geometry_state(self, graph, item, role):
        if not item or item['type'] != OBJECT_ARRAY or not item['connections_known'] or item['mode'] not in (
                'empty', 'direct', 'fanin'):
            raise ValueError('The destination needs a resolved geometry array and identifiable incoming wires.')
        parts = item['contributions']
        state = {'mode': item['mode'], 'entries': [], 'wire': None, 'exposure': None, 'builder': None}
        state['fanin'] = item['mode'] == 'fanin'
        if item['mode'] == 'empty':
            # Maya serializes the fan-in key even when the list of child names is empty.
            document = json.loads(self.commands.getAttr(graph + '.saveContainerToJSON'))
            roots = document.get('compounds') or []
            node, port = item['endpoint'].split('.', 1)
            instance = next((n for n in roots[0].get('compoundNodes', ()) if n.get('nodeName') == node[1:]),
                            None) if len(roots) == 1 else None
            if instance is None:
                raise ValueError('Cannot identify the empty array input on ' + node)
            state['fanin'] = port in instance.get('fanInPortNames', {})
        if item['mode'] == 'direct':
            ref, = parts[0]['sources']
            if ref['kind'] == 'graph_input' or ref.get('input_group_port'):
                state.update(exposure=ref['port'], wire='.' + ref['port'])
            elif ref.get('type_name') == 'BifrostGraph,Core::Array,build_array' and ref['port'] == 'array':
                builder = ref['node']
                state.update(builder=builder, wire=builder + '.array')
                parts = geometry_builder_parts(self.commands, graph, builder)
                state['shared'] = len(query_list(self.commands.vnnNode(
                    graph, builder, listConnectedNodes=True, connectedTo='array'))) != 1
        elif item['mode'] == 'fanin':
            if any(part['type'] != 'Object' for part in parts):
                raise ValueError('The geometry fan-in includes a whole-array contribution.')
            state['wire'] = item['endpoint']
        settings_by_path = {}
        for part in parts:
            for entry in self.geometry_element_entries(graph, part, role):
                if 'settings' in entry and settings_by_path.setdefault(entry['path'], entry['settings']) != entry['settings']:
                    raise ValueError('The same shape has different import settings on this input: ' + entry['path'])
                state['entries'].append(dict(entry, destination=part['endpoint']))
        if state['fanin']:
            # Picks made by earlier versions could move wires across fixed slots. Recognize the displaced,
            # uniquely named Maya import when its original socket now holds a file prim.
            entries = state['entries']
            children = {e['destination'].rsplit('.', 1)[-1]: e for e in entries}
            for index, entry in enumerate(entries, 1):
                alias = entry['wire'][1:] if entry['wire'].startswith('.') else ''
                other = children.get(alias)
                child = entry['destination'].rsplit('.', 1)[-1]
                if (other and usd_address(other['path']) and child == 'geometry_' + str(index)
                        and sum(e['wire'] == entry['wire'] for e in entries) == 1):
                    state.setdefault('displaced_children', {}).update({child: alias, alias: child})
        return state

    def geometry_source_row(self, graph, compound, role, mappings, inputs, choices, ports):
        """A geometry input fed by whichever source feeds it now: a file reader, the stock USD reader or a Maya import."""
        mapping, state = mappings[0], inputs[mappings[0]['port']]
        incoming = state['incoming']
        if role.get('element_layout'):
            routes = [inputs[m['port']].get('ordered') for m in mappings]
            sequences = [[entry['path'] for entry in route['entries']] if route else [] for route in routes]
            entries = [entry for route in routes if route for entry in route['entries']]
            if not entries:
                return {'status': 'Disconnected', 'objects': [], 'source': None}
            if not all(paths == sequences[0] for paths in sequences):
                return {'status': 'Partial', 'objects': list(dict.fromkeys(entry['path'] for entry in entries)),
                        'source': None, 'note': 'The inputs for this role have different geometry selections.'}
            error = next((entry['error'] for entry in entries if entry['error']), None)
            if not error and any(route.get('displaced_children') for route in routes if route):
                error = 'A file prim occupies a Maya import’s named slot. Fix restores the slot names in this order.'
            row = {'status': 'Partial' if error else 'Connected', 'objects': sequences[0], 'source': sequences[0]}
            if error:
                row['note'] = error
            elif any(entry.get('topology_changes') for entry in entries):
                row.update(tier='typed', note=STOCK_TOPOLOGY_NOTE)
            return row
        if 'slot_index' not in mapping and len(mappings) == 1 and incoming and not incoming.startswith('.'):
            route = file_reader_route(self.commands, graph, compound, mapping['port'])
            if route:
                return self.file_row(role, mapping, route)
            if 'mesh' in geometry_families(role) and stock_usd_route(self.commands, graph, compound, mapping['port']):
                return self.stock_usd_row(graph, compound, mapping, state)
        if file_role(role):
            return {'status': 'Partial' if incoming else 'Disconnected', 'objects': [], 'source': None}
        if stock_usd_role(role) and not (incoming or '').startswith('.'):
            return self.stock_usd_row(graph, compound, mapping, state)
        if stock_usd_role(role):  # A stock USD input on a Maya mesh reads as one mesh import.
            role = dict(role, kind='geometry_source', node_types=['mesh'])
        return self.geometry_row(graph, compound, role, mappings, inputs, choices, ports)

    def stock_usd_orphan(self, graph, filename, prim, animated, whole_array, claimed):
        """A chain a Disconnect left behind is reused, so reconnecting does not pile up readers."""
        c, found = self.commands, []

        for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            reader = '/' + name.lstrip('/')
            if (reader in claimed or c.vnnNode(graph, reader, queryTypeName=True) != STOCK_USD_NODES['reader']
                    or not self.created_reader(graph, reader)):
                continue
            uses = root_peers(c, graph, reader, 'mesh')
            source = reader + '.mesh'
            if uses:
                element, _, port = uses[0].rpartition('.')
                if (len(uses) != 1 or port != 'array' or not element.strip('/')
                        or c.vnnNode(graph, element, queryTypeName=True) != STOCK_USD_NODES['element']
                        or root_peers(c, graph, element, 'value')):
                    continue
                source = element + '.value'
            route = stock_usd_output_route(c, graph, source, element_only=bool(uses))
            if (not route or (route['file'], route['prim'], bool(route['time'])) != (filename, prim, animated)
                    or not self.created_reader(graph, route['stage'])
                    or root_peers(c, graph, route['stage'], 'stage') != [reader + '.stage']
                    or not self.standard_usd_open_settings(graph, route['stage'])):
                continue
            frame = root_peers(c, graph, reader, 'frame')
            if frame and (frame != [route['time'] + '.frame']
                          or c.vnnNode(graph, route['time'], queryTypeName=True) != STOCK_USD_NODES['time']):
                continue
            found.append(route)
        # One operation may reconnect several inputs: each needs its own chain, of its own shape if one exists.
        chain = next((item for item in found if (item['element'] is None) == whole_array), found[0] if found else None)
        if chain:
            claimed.add(chain['reader'])
        return chain

    def stock_usd_action(self, graph, item, check, claimed):
        """Change the reader already feeding this input, or give it one of its own."""
        compound, port = item['endpoint'].rsplit('.', 1)
        filename, prim = usd_address(item['source'])
        route = (stock_usd_route(self.commands, graph, compound, port)
                 if item['incoming'] and not item['incoming'].startswith('.') else None)
        whole = item['port_type'] != 'Object'
        if (route and (route['file'], route['prim']) == (filename, prim) and (route['element'] is None) == whole
                and bool(route['time']) == check['animated'] and not route['shared']):
            return None
        own = route if route and not route['shared'] and route['file'] == filename else None
        return ('stock_usd', {'graph': graph, 'graph_uuid': self.node_uuid(graph), 'endpoint': item['endpoint'],
                              'whole_array': whole, 'file': filename, 'prim': prim, 'animated': check['animated'],
                              'incoming': item['incoming'],
                              'chain': own or self.stock_usd_orphan(graph, filename, prim, check['animated'], whole, claimed)})

    def reader_frame(self, graph, node):
        """What drives a file reader's frame: (to_long cast or None, time node or None); None when anything else does."""
        c = self.commands

        peers = partial(root_peers, c, graph)

        frame, cast = peers(node, 'frame'), None
        if not frame:
            return None, None
        if len(frame) == 1 and c.vnnNode(graph, frame[0].rpartition('.')[0], queryTypeName=True) == FILE_READER_CAST:
            cast = frame[0].rpartition('.')[0]
            frame = peers(cast, 'from')
        clock = frame[0].rpartition('.')[0] if len(frame) == 1 and frame[0].endswith('.frame') else None
        if clock is None or c.vnnNode(graph, clock, queryTypeName=True) != STOCK_USD_NODES['time']:
            return None
        return cast, clock

    def file_reader_orphan(self, graph, check, claimed, rate=None):
        """A reader of this kind that a Disconnect left feeding nothing, or only its own unused get_from_array, is
        reused, so reconnecting does not pile up readers."""
        c, spec = self.commands, FILE_READERS[check['reader']]

        peers = partial(root_peers, c, graph)

        for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            node = '/' + name.lstrip('/')
            if (node in claimed or c.vnnNode(graph, node, queryTypeName=True) != spec['definition']
                    or not self.created_reader(graph, node)):
                continue
            settings = {'filename': check['path'], 'directory': ''}
            if rate is not None:
                settings['frame_rate'] = rate
            if any(peers(node, setting) or c.vnnNode(graph, node, queryPortDefaultValues=setting) != value
                   for setting, value in settings.items()):
                continue
            used = reader_output_uses(c, graph, node)
            frame = self.reader_frame(graph, node)
            if len(used) > 1 or frame is None or frame[1] is None or (frame[0] is not None) != (spec['frame'] == 'long'):
                continue
            element = None
            if used:
                output, peer = used[0]
                element = peer.rpartition('.')[0]
                if (output != check['output'] or not check['element'] or peer.rpartition('.')[2] != 'array'
                        or c.vnnNode(graph, element, queryTypeName=True) != STOCK_USD_NODES['element']
                        or peers(element, 'value') or peers(element, 'index')
                        or c.vnnNode(graph, element, queryPortDefaultValues='index') != '0'):
                    continue
            claimed.add(node)
            return {'reader': node, 'element': element, 'cast': frame[0], 'time': frame[1]}
        return None

    def file_reader_action(self, graph, item, claimed):
        """Keep the reader already feeding this input when it reads the file as the input needs; otherwise give the input
        its own: the file, the scene frame, the output the input takes and, for Alembic, the scene's frame rate."""
        compound, port = item['endpoint'].rsplit('.', 1)
        check = item['file']
        route = (file_reader_route(self.commands, graph, compound, port)
                 if item['incoming'] and not item['incoming'].startswith('.') else None)
        rate = self.scene_frame_rate() if check['reader'] == 'alembic' else None
        fits = bool(route) and (route['kind'] == check['reader'] and route['output'] == check['output']
                                and (route['element'] is not None) == check['element'] and not route['shared']
                                and route['time'] is not None
                                and (route['cast'] is not None) == (FILE_READERS[route['kind']]['frame'] == 'long'))
        if fits and route['file'] == check['path'] and route['frame_rate'] == rate:
            return None
        chain = ({key: route[key] for key in ('reader', 'element', 'cast', 'time')} if fits
                 else self.file_reader_orphan(graph, check, claimed, rate))
        return ('file_reader', {'graph': graph, 'graph_uuid': self.node_uuid(graph), 'endpoint': item['endpoint'],
                                'reader': check['reader'], 'output': check['output'], 'file': check['path'],
                                'element': check['element'], 'frame_rate': rate, 'incoming': item['incoming'], 'chain': chain})

    def connect_file_reader(self, request, journal):
        """One journaled edit: every node, wire and value it adds or changes comes back out on failure."""
        graph, identity, spec = request['graph'], request['graph_uuid'], FILE_READERS[request['reader']]
        chain = deepcopy(request['chain']) or {'reader': None, 'element': None, 'cast': None, 'time': None}

        def link(source, destination):
            self.perform(('link', graph, source, destination), journal)

        if chain['reader'] is None:
            chain['reader'] = self._stock_node(graph, identity, spec['definition'], journal)
        self._stock_literal(graph, chain['reader'], 'filename', request['file'], journal)
        self._stock_literal(graph, chain['reader'], 'directory', '', journal)
        if request['frame_rate'] is not None:
            self._stock_literal(graph, chain['reader'], 'frame_rate', request['frame_rate'], journal)
        if chain['time'] is None:
            chain['time'] = self._stock_node(graph, identity, STOCK_USD_NODES['time'], journal)
            if spec['frame'] == 'long':
                chain['cast'] = self._stock_node(graph, identity, FILE_READER_CAST, journal)
                link(chain['time'] + '.frame', chain['cast'] + '.from')
                link(chain['cast'] + '.long', chain['reader'] + '.frame')
            else:
                link(chain['time'] + '.frame', chain['reader'] + '.frame')
        source = chain['reader'] + '.' + request['output']
        if request['element']:
            if chain['element'] is None:
                chain['element'] = self._stock_node(graph, identity, STOCK_USD_NODES['element'], journal)
                link(source, chain['element'] + '.array')
            source = chain['element'] + '.value'
        if request['incoming'] != source:
            if request['incoming']:
                self.perform(('unlink', graph, request['incoming'], request['endpoint']), journal)
            link(source, request['endpoint'])

    def _stock_literal(self, graph, node, port, value, journal):
        c = self.commands
        before = c.vnnNode(graph, node, queryPortDefaultValues=port)
        if before != value:
            journal.append(('restore_stock_literal', graph, node, port, before))
            c.vnnChangeBracket(graph, open=True)
            try:
                c.vnnNode(graph, node, setPortDefaultValues=[port, value])
            finally:
                c.vnnChangeBracket(graph, close=True)

    def created_reader(self, graph, node):
        """The instance mark and matching settings allow a spare's output to be reused without rewriting it."""
        origin = query_list(self.commands.vnnNode(graph, node, queryMetaData=READER_ORIGIN))
        return bool(origin) and origin == [json.dumps([self.node_uuid(graph), node])]

    def _stock_node(self, graph, identity, definition, journal):
        c = self.commands
        before = set(query_list(c.vnnCompound(graph, '/', listNodes=True)))
        attempted = False
        try:
            with self.graph_edit(graph, identity):
                attempted = True
                c.vnnCompound(graph, '/', addNode=definition)
        finally:
            created = set(query_list(c.vnnCompound(graph, '/', listNodes=True))) - before
            if attempted and len(created) == 1:
                node = '/' + next(iter(created)).lstrip('/')
                if c.vnnNode(graph, node, queryTypeName=True) == definition:
                    journal.append(('remove_stock_node', graph, node))
        if len(created) != 1 or not journal or journal[-1] != ('remove_stock_node', graph, node):
            raise RuntimeError('Bifrost did not create one ' + definition.rsplit(',', 1)[-1] + ' node.')
        if definition in READER_DEFINITIONS:
            with self.graph_edit(graph, identity):
                c.vnnNode(graph, node, setMetaData=[READER_ORIGIN, json.dumps([identity, node])])
            if not self.created_reader(graph, node):
                raise RuntimeError('Bifrost did not retain the connector origin on ' + node)
        return node

    def stock_usd_output(self, request, journal):
        """Prepare the verified stock output without changing any destination wire."""
        graph, identity = request['graph'], request['graph_uuid']
        chain = deepcopy(request['chain']) or {'stage': None, 'reader': None, 'element': None, 'time': None}

        def link(source, destination):
            self.perform(('link', graph, source, destination), journal)

        if chain['reader'] is None:
            chain['stage'] = self._stock_node(graph, identity, STOCK_USD_NODES['stage'], journal)
            chain['reader'] = self._stock_node(graph, identity, STOCK_USD_NODES['reader'], journal)
            link(chain['stage'] + '.stage', chain['reader'] + '.stage')
        self._stock_literal(graph, chain['stage'], 'file', request['file'], journal)
        self._stock_literal(graph, chain['reader'], 'prim_path', request['prim'], journal)
        if request['animated'] and chain['time'] is None:
            chain['time'] = self._stock_node(graph, identity, STOCK_USD_NODES['time'], journal)
            link(chain['time'] + '.frame', chain['reader'] + '.frame')
        elif chain['time'] is not None and not request['animated']:
            self.perform(('unlink', graph, chain['time'] + '.frame', chain['reader'] + '.frame'), journal)
        if request['whole_array']:
            source = chain['reader'] + '.mesh'
        else:
            if chain['element'] is None:
                chain['element'] = self._stock_node(graph, identity, STOCK_USD_NODES['element'], journal)
                link(chain['reader'] + '.mesh', chain['element'] + '.array')
            source = chain['element'] + '.value'
        return source

    def connect_stock_usd(self, request, journal):
        graph = request['graph']
        source = self.stock_usd_output(request, journal)
        if request['incoming'] != source:
            if request['incoming']:
                self.perform(('unlink', graph, request['incoming'], request['endpoint']), journal)
            self.perform(('link', graph, source, request['endpoint']), journal)

    # USD pairs: at the graph root, an opener into <object>_usd_stage and a prim path on
    # <object>_usd_prim; nothing inside the compound changes.

    def usd_stage_file(self, proxy):
        """The saved file behind an Outliner stage's proxy; the graph reads that file, not Maya's in-memory stage."""
        c = self.commands
        if not c.objExists(proxy) or c.nodeType(proxy) != 'mayaUsdProxyShape':
            raise ValueError('The USD stage is no longer in the scene: ' + proxy)
        filename, name = c.getAttr(proxy + '.filePath') or '', proxy_label(proxy)
        maker = self.usd_stage_maker(proxy) if not filename else None
        if maker:
            raise ValueError('{} is made by {}, and a stage made in one graph reaches another only through a saved '
                             'file. Save the stage to a file and pick the file, or put the compound in {}.'.format(
                                 name, maker, maker))
        if not filename:
            raise ValueError('{} has never been saved, so the graph cannot open it. Save the stage to a file, '
                             'then pick it again.'.format(name))
        if not os.path.isabs(filename):
            raise ValueError("{}'s file path is relative, and the graph opens only a full path: {}".format(name, filename))
        if not os.path.isfile(filename):
            raise ValueError("{}'s file is missing: {}".format(name, filename))
        return filename

    def scene_picks(self, available):
        """What the artist has selected in the scene, in selection order, as the selector's own choices: a Maya object,
        or its shape or transform when the selector lists that instead, and a prim in an Outliner stage. Anything the
        selector does not list is ignored. Reading the selection only preselects, so it never stops the selector."""
        c, picks = self.commands, []
        try:
            selection = query_list(c.ls(selection=True, long=True, ufeObjects=True))
            for item in selection:
                if ',' in item:  # A USD prim: its stage's proxy, then the prim path.
                    proxy, _, prim = item.partition(',')
                    names = query_list(c.ls(proxy, long=True))
                    candidates = [usd_stage_choice(names[0], prim)] if len(names) == 1 and prim.startswith('/') else []
                    if candidates and candidates[0] not in available:
                        files = [(choice, addr[0]) for choice in available if (addr := usd_address(choice)) and addr[1] == prim]
                        if files:
                            try:
                                key = usd_file_key(self.usd_stage_file(names[0]))
                            except (OSError, RuntimeError, ValueError):
                                continue
                            candidates = [choice for choice, filename in files if usd_file_key(filename) == key]
                else:
                    candidates = query_list(c.ls(item, long=True))[:1]
                    if candidates and candidates[0].startswith('|'):
                        if 'shape' in query_list(c.nodeType(candidates[0], inherited=True)):  # A shape: its transform.
                            candidates += query_list(c.listRelatives(candidates[0], parent=True, fullPath=True))
                        else:  # A transform: its shape.
                            candidates += query_list(c.listRelatives(candidates[0], shapes=True, noIntermediate=True,
                                                                     fullPath=True))
                pick = next((candidate for candidate in candidates if candidate in available), None)
                if pick is not None and pick not in picks:
                    picks.append(pick)
        except Exception:  # Any host failure here costs only the preselection.
            return []
        return picks

    def usd_stage_maker(self, proxy):
        """The graph whose stage output drives an Outliner stage, as Bifrost wires a graph's stage output to a proxy it
        makes, or None. Such a stage has no file."""
        c = self.commands
        try:
            sources = query_list(c.listConnections(proxy + '.stageCacheId', source=True, destination=False, shapes=True))
            for node in sources:
                graphs = [node] if c.nodeType(node) in GRAPH_TYPES else [
                    shape for shape in query_list(c.listRelatives(node, shapes=True, fullPath=True))
                    if c.nodeType(shape) in GRAPH_TYPES]
                if graphs:
                    return graph_label(query_list(c.ls(graphs[0], long=True))[0])
        except (RuntimeError, ValueError, IndexError):
            return None  # An unreadable driver is not a graph's stage; the stage reads as never saved.
        return None

    def usd_stage_note(self, proxy):
        """'' unless an Outliner stage has edits absent from its file, which the graph cannot see."""
        try:
            import mayaUsd.ufe
            stage = mayaUsd.ufe.getStage(query_list(self.commands.ls(proxy, long=True))[0])
            dirty = usd_stage_edits(stage)[1] if stage else []
        except Exception:  # Without MayaUSD's Python there is no unsaved state to report.
            return ''
        if not dirty:
            return ''
        action = PUBLISH_USD_EDITS if any(layer.anonymous for layer in dirty) else SAVE_USD_EDITS
        return '{} has unsaved changes. {}'.format(proxy_label(proxy), action)

    def usd_pick_check(self, pick, prim_type, render_settings=False, file_only=False):
        """Check with pxr that the picked prim is in the saved file and has the object's recorded schema type."""
        filename = pick['file'] if pick['kind'] == 'file' else self.usd_stage_file(pick['proxy'])
        if not os.path.isabs(filename):
            raise ValueError('Choose a USD file by its full path: ' + filename)
        facts = (self.usd_camera_facts(filename) if file_only else
                 self.render_settings_facts(filename) if render_settings else self.stock_usd_facts(filename))
        types = {item['path']: item['type'] for item in facts['prims']}
        if pick['prim'] not in types:
            raise ValueError('{} is not in {}.'.format(pick['prim'], os.path.basename(filename)))
        actual = types[pick['prim']]
        fits = (next(item['render_settings'] for item in facts['prims'] if item['path'] == pick['prim'])
                if render_settings else usd_type_matches(actual, prim_type))
        if not fits:
            raise ValueError('{} {}, and this object takes a {} prim.'.format(
                pick['prim'], 'is a ' + actual if actual else 'has no type', prim_type))
        result = {'kind': pick['kind'], 'file': filename, 'prim': pick['prim'], 'type': actual}
        if render_settings:
            result['saved_layers'] = facts['layers']
        if pick['proxy']:
            result['proxy'] = (pick['proxy'], self.node_uuid(pick['proxy']))
        return result

    def string_feed(self, graph, node, port):
        """What sets a string input of a root node or compound: its own literal, a graph input with its Maya source,
        or another node."""
        c = self.commands
        peers = query_list(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=port))
        if not peers:
            value = c.vnnNode(graph, node, queryPortDefaultValues=port)
            return {'kind': 'literal', 'value': value if isinstance(value, str) else ''}
        name = root_graph_input(c, graph, peers[0]) if len(peers) == 1 else None
        if name is None:
            return {'kind': 'node', 'value': '', 'peers': sorted('/' + peer.lstrip('/') for peer in peers)}
        value = c.getAttr(graph + '.' + name)
        source = c.connectionInfo(graph + '.' + name, sourceFromDestination=True)
        return {'kind': 'input', 'name': name, 'value': value if isinstance(value, str) else '', 'maya': source or None}

    def opener_stage(self, graph, opener, feed=None):
        """The stage an open_usd_stage opens: a file named by its literal or by a graph input nothing in Maya feeds, or
        an Outliner stage whose filePath feeds that graph input. None for anything else."""
        c = self.commands
        if feed is None:
            feed = self.string_feed(graph, opener, 'file')
        if feed['kind'] == 'node':
            return None
        if not feed.get('maya'):
            return {'kind': 'file', 'file': feed['value'], 'proxy': None} if feed['value'] else None
        node, _, attribute = feed['maya'].partition('.')
        if attribute != 'filePath' or not c.objExists(node) or c.nodeType(node) != 'mayaUsdProxyShape':
            return None
        return {'kind': 'stage', 'file': None, 'proxy': query_list(c.ls(node, long=True))[0]}

    @staticmethod
    def usd_sample_number(value):
        if isinstance(value, bool):
            raise ValueError('Enter a finite USD time code.')
        try:
            number = float(value)
        except (TypeError, ValueError, OverflowError) as error:
            raise ValueError('Enter a finite USD time code.') from error
        if not math.isfinite(number) or abs(number) > 3.402823466e38:
            raise ValueError('Enter a finite USD time code in the float range.')
        return struct.unpack('<f', struct.pack('<f', number))[0]

    def usd_time_input(self, graph, compound, port):
        """Observe a literal, an external driver, or the exact native time adapter feeding this input."""
        c = self.commands
        peers = query_list(c.vnnNode(graph, compound, listConnectedNodes=True, connectedTo=port))
        if not peers:
            return {'kind': 'literal', 'value': self.usd_sample_number(
                c.vnnNode(graph, compound, queryPortDefaultValues=port)), 'source': None}
        if len(peers) != 1:
            raise ValueError('The USD time input has ambiguous incoming connections.')
        boundary = root_graph_input(c, graph, peers[0])
        source = '.' + boundary if boundary else '/' + peers[0].lstrip('/')
        external = {'kind': 'external', 'source': source}
        node, _, outlet = source.rpartition('.')
        if not node or outlet != 'time_code':
            return external
        document = json.loads(c.getAttr(graph + '.saveContainerToJSON'))
        root = document['compounds'][0]
        instance = next((item for item in root.get('compoundNodes', []) if item['nodeName'] == node.lstrip('/')), None)
        body = next((item for item in root.get('compounds', [])
                     if instance and item['name'] == instance['nodeType']), None)
        if body is None:
            return external
        ports = [(item['portName'], item['portType'], item['portDirection']) for item in body.get('ports', [])]
        if len(ports) != len(USD_TIME_PORTS) or set(ports) != set(USD_TIME_PORTS):
            return external
        nodes = {item['nodeName']: item.get('nodeType') or 'Core::Constants::' + item.get('valueType', '')
                 for item in body.get('compoundNodes', [])}
        edges = {(item['source'], item['target'].replace('seconds_to_code.first.', 'seconds_to_code.'))
                 for item in body.get('connections', [])}
        if (len(body.get('compoundNodes', [])) != len(USD_TIME_NODES) or nodes != USD_TIME_NODES or edges != set(USD_TIME_EDGES) or body.get('compounds')
                or len(body.get('connections', [])) != len(USD_TIME_EDGES)):
            raise ValueError('The native USD time adapter was modified; preserve it and review its wiring.')
        surfaces = {
            'clock': ((), ('seconds', 'ticks', 'frame', 'frame_length')),
            'rate': (('value',), ('output',)),
            'sample': (('condition', 'true_case', 'false_case'), ('output',))}
        multiply = next(item for item in body['compoundNodes'] if item['nodeName'] == 'seconds_to_code')
        if (multiply.get('multiInPortNames') != ['scene_seconds', 'rate_value']
                or c.vnnNode(graph, node + '/seconds_to_code', queryPortDataType='output') != 'float'):
            raise ValueError('The USD time multiply operands were modified.')
        for child, (inputs, outputs) in surfaces.items():
            for direction, expected in (('inputPort', inputs), ('outputPort', outputs)):
                if set(query_list(c.vnnNode(graph, node + '/' + child, listPorts=True, **{direction: True}))) != set(expected):
                    raise ValueError('The native USD time adapter port structure was modified.')
        configuration = json.loads(self.usd_time_configuration_record(graph, node))
        rate = self.usd_sample_number(c.vnnNode(graph, node + '/rate', queryPortDefaultValues='value'))
        if (not isinstance(configuration, dict) or set(configuration) != {'version', 'file', 'rate'}
                or type(configuration['version']) is not int or configuration['version'] != 1 or not isinstance(configuration['file'], str)
                or not os.path.isabs(configuration['file']) or rate <= 0 or rate != configuration['rate']):
            raise ValueError('The USD time adapter rate was authored or its file configuration changed; preserve it.')
        consumers = sorted('/' + item.lstrip('/') for item in query_list(
            c.vnnNode(graph, node, listConnectedNodes=True, connectedTo='time_code')))
        controls = {}
        for name in ('follow_timeline', 'fixed_time_code'):
            value = c.vnnNode(graph, node, queryPortDefaultValues=name)
            if name == 'follow_timeline':
                if str(value).lower() not in ('true', 'false', '0', '1'):
                    raise ValueError('The USD time mode cannot be read.')
                value = str(value).lower() in ('true', '1')
            else:
                value = self.usd_sample_number(value)
            controls[name] = {'value': value, 'drivers': sorted(query_list(
                c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=name)))}
        return {'kind': 'managed', 'node': node, 'source': source, 'controls': controls,
                'consumers': consumers, 'configuration': configuration}

    def create_usd_time(self, graph, identity, fixed, configuration, journal):
        """Build an isolated, fully native graph adapter; its group is the rollback boundary."""
        c = self.commands
        names = set(query_list(c.vnnCompound(graph, '/', listNodes=True)))
        name, suffix = 'usd_sample_time', 1
        while name in names:
            name, suffix = 'usd_sample_time' + str(suffix), suffix + 1
        node = '/' + name
        owned = {'graph': graph, 'graph_uuid': identity, 'node': node, 'children': []}
        try:
            with self.graph_edit(graph, identity):
                c.vnnCompound(graph, '/', create=name)
        finally:
            if name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
                journal.append(('remove_usd_time', owned))
        for port, kind, direction in USD_TIME_PORTS:
            with self.graph_edit(graph, identity):
                c.vnnCompound(graph, node, **{'createInputPort' if direction == 'input' else 'createOutputPort': [port, kind]})
        for child, fqn in USD_TIME_NODES.items():
            before = set(query_list(c.vnnCompound(graph, node, listNodes=True)))
            try:
                with self.graph_edit(graph, identity):
                    c.vnnCompound(graph, node, addNode='BifrostGraph,' + fqn.rsplit('::', 1)[0] + ',' + fqn.rsplit('::', 1)[1])
            finally:
                added = set(query_list(c.vnnCompound(graph, node, listNodes=True))) - before
                owned['children'].extend((name, fqn) for name in added)
            if len(added) != 1:
                raise RuntimeError('Bifrost did not create one native USD time node.')
            original = added.pop()
            if original != child:
                try:
                    with self.graph_edit(graph, identity):
                        c.vnnCompound(graph, node, renameNode=[original, child])
                finally:
                    if child in query_list(c.vnnCompound(graph, node, listNodes=True)):
                        owned['children'] = [(child if name == original else name, kind) for name, kind in owned['children']]
        with self.graph_edit(graph, identity):
            for port in ('scene_seconds', 'rate_value'):
                c.vnnNode(graph, node + '/seconds_to_code', createInputPort=[port, 'float'])
            if query_list(c.vnnNode(graph, node + '/seconds_to_code', listPorts=True, inputPort=True)) != ['scene_seconds', 'rate_value']:
                raise RuntimeError('Bifrost changed the native multiply operand names or order.')
        with self.graph_edit(graph, identity):
            c.vnnNode(graph, node + '/rate', setPortDefaultValues=['value', str(configuration['rate'])])
        self.write_usd_time_setting(graph, identity, node, USD_TIME_CONFIGURATION, 'string',
                                    json.dumps(configuration, sort_keys=True))
        def address(endpoint, direction):
            return node + ('/input' if direction == 'source' else '/output') + endpoint if endpoint.startswith('.') else node + '/' + endpoint
        for source, destination in USD_TIME_EDGES:
            with self.graph_edit(graph, identity):
                try:
                    c.vnnConnect(graph, address(source, 'source'), address(destination, 'destination'))
                except RuntimeError as error:
                    raise RuntimeError('Cannot wire USD time adapter: {} → {}.'.format(source, destination)) from error
        with self.graph_edit(graph, identity):
            c.vnnNode(graph, node, setPortDefaultValues=['follow_timeline', '1'])
            c.vnnNode(graph, node, setPortDefaultValues=['fixed_time_code', str(fixed)])
            # Bifrost applies this rule to the literal checkbox in its Parameter Editor.
            c.vnnCompound(graph, node, setMetaData=['UILayout', json.dumps({
                'NodeLayout': {
                    'hideUndeclaredPorts': False,
                    'items': [
                        {'port': 'follow_timeline'},
                        {
                            'condition': {'action': 'disable', 'op': '==', 'port': 'follow_timeline', 'value': ''},
                            'group': 'Disable based on: follow_timeline',
                            'items': [{'port': 'fixed_time_code'}],
                            'unique_id': 1,
                        },
                    ],
                },
            })])
        return node

    def remove_usd_time(self, owned):
        c, graph, node = self.commands, owned['graph'], owned['node']
        if self.node_uuid(graph) != owned['graph_uuid']:
            raise ValueError('The graph was replaced; preserve its USD time adapter.')
        if node.lstrip('/') not in query_list(c.vnnCompound(graph, '/', listNodes=True)):
            return
        children = set(query_list(c.vnnCompound(graph, node, listNodes=True))) - {'input', 'output'}
        if not children <= set(dict(owned['children'])) or any(
                c.vnnNode(graph, node + '/' + name, queryTypeName=True) != 'BifrostGraph,' + kind.rsplit('::', 1)[0] + ',' + kind.rsplit('::', 1)[1]
                for name, kind in owned['children'] if name in children):
            raise ValueError('The new USD time adapter gained an outside node; preserve it.')
        for direction in ('inputPort', 'outputPort'):
            for port in query_list(c.vnnNode(graph, node, listPorts=True, **{direction: True})):
                if (port, c.vnnNode(graph, node, queryPortDataType=port), 'input' if direction == 'inputPort' else 'output') not in USD_TIME_PORTS:
                    raise ValueError('The new USD time adapter gained an outside port; preserve it.')
                if query_list(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=port)):
                    raise ValueError('The new USD time adapter still has external connections; preserve it.')
        with self.graph_edit(graph, owned['graph_uuid']):
            c.vnnCompound(graph, '/', removeNode=node.lstrip('/'))

    def usd_sampling_plan(self, preset, targets, paths, role_id, changes):
        if changes is None:
            return None
        if (not isinstance(changes, dict) or not changes or set(changes) - {'follow_timeline', 'fixed_time_code'}
                or 'follow_timeline' in changes and type(changes['follow_timeline']) is not bool
                or paths is None or len(targets) != 1 or role_id is None):
            raise ValueError('Choose one saved USD camera and valid time controls.')
        role = next((item for item in preset['sources'] if item['id'] == role_id), None)
        if not role or not role.get('usd', {}).get('time'):
            raise ValueError('This preset has no declared USD sampling input.')
        matches = [part for part in planned_parts(targets) if part.get('part') == role['usd'].get('target')]
        if len(matches) != 1:
            raise ValueError('The USD time control must identify one target.')
        target = matches[0]
        pick = usd_pick(paths.get(role_id))
        if not pick or pick['kind'] != 'file':
            raise ValueError('Choose a camera in a saved USD file to set its sampling time.')
        route = target['usd'][role_id]
        if route.get('stage_note') or route.get('prim_note'):
            raise ValueError(route.get('stage_note') or route['prim_note'])
        before = route['time']
        if before['kind'] not in ('literal', 'managed'):
            raise ValueError(before.get('error') or 'The USD time input has an authored driver; preserve it and edit that driver instead.')
        if before['kind'] == 'managed':
            endpoint = target['key'][1] + '.' + role['usd']['time']
            current = route.get('stage')
            if (before['consumers'] != [endpoint] or current and
                    before['configuration']['file'] != current.get('file')):
                raise ValueError('The USD time adapter is shared or its Stage wiring changed; preserve it.')
            if any(control['drivers'] for control in before['controls'].values()):
                raise ValueError('The USD time controls have authored drivers; preserve those connections.')
            wanted = {name: control['value'] for name, control in before['controls'].items()}
        else:
            wanted = {'follow_timeline': True, 'fixed_time_code': before['value']}
        wanted.update(changes)
        wanted['fixed_time_code'] = self.usd_sample_number(wanted['fixed_time_code'])
        configuration = self.usd_time_metadata(pick['file'])
        if (before['kind'] == 'managed' and configuration == before['configuration']
                and wanted == {name: control['value'] for name, control in before['controls'].items()}):
            return None
        return {'graph': target['key'][0], 'graph_uuid': target['graph_uuid'], 'compound': target['key'][1],
                'port': role['usd']['time'], 'configuration': configuration,
                'before': deepcopy(before), 'wanted': wanted}

    def usd_time_structure(self, graph, node):
        root = json.loads(self.commands.getAttr(graph + '.saveContainerToJSON'))['compounds'][0]
        instance = next(item for item in root['compoundNodes'] if item['nodeName'] == node.lstrip('/'))
        body = next(item for item in root['compounds'] if item['name'] == instance['nodeType'])
        return {key: body.get(key) for key in ('name', 'ports', 'compoundNodes', 'connections', 'compounds')}

    @staticmethod
    def usd_time_literal_value(kind, value):
        if kind == 'float':
            return ConnectionScene.usd_sample_number(value)
        if kind == 'bool':
            return str(value).lower() in ('true', '1')
        return value

    def usd_time_configuration_record(self, graph, node):
        values = query_list(self.commands.vnnNode(graph, node, queryMetaData=USD_TIME_CONFIGURATION))
        if len(values) != 1 or not isinstance(values[0], str) or not values[0]:
            raise ValueError('The USD time adapter needs one configuration metadata record.')
        return values[0]

    def usd_time_setting(self, graph, node, port):
        if port == USD_TIME_CONFIGURATION:
            return 'string', self.usd_time_configuration_record(graph, node), False
        c = self.commands
        return (c.vnnNode(graph, node, queryPortDataType=port),
                c.vnnNode(graph, node, queryPortDefaultValues=port),
                bool(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=port)))

    def write_usd_time_setting(self, graph, identity, node, port, kind, value):
        with self.graph_edit(graph, identity):
            if port == USD_TIME_CONFIGURATION:
                self.commands.vnnNode(graph, node, setMetaData=[port, value])
            else:
                self.commands.vnnNode(graph, node, setPortDefaultValues=[port, value])
        actual_kind, stored, driven = self.usd_time_setting(graph, node, port)
        if (actual_kind != kind or driven or self.usd_time_literal_value(kind, stored) !=
                self.usd_time_literal_value(kind, value)):
            raise RuntimeError('Bifrost did not retain the USD time setting on ' + node + '.' + port)

    def usd_time_literal(self, graph, adapter, node, port, value, journal, expected=None):
        """Recovery restores our own write only; a later authored value or replacement stays intact."""
        kind, before, driven = self.usd_time_setting(graph, node, port)
        if expected is not None and (self.usd_time_literal_value(kind, before) != self.usd_time_literal_value(kind, expected)
                or driven):
            raise ValueError('The USD time control changed before this write; preserve the authored value.')
        if before == value:
            return
        request = {'graph': graph, 'graph_uuid': self.node_uuid(graph), 'adapter': adapter,
                   'structure': self.usd_time_structure(graph, adapter), 'node': node, 'port': port,
                   'type': kind, 'before': before, 'written': value}
        journal.append(('restore_usd_time_literal', request))
        self.write_usd_time_setting(graph, request['graph_uuid'], node, port, kind, value)

    def restore_usd_time_literal(self, request):
        graph, node, port = request['graph'], request['node'], request['port']
        def normalized(value):
            return self.usd_time_literal_value(request['type'], value)
        if (self.node_uuid(graph) != request['graph_uuid']
                or self.usd_time_structure(graph, request['adapter']) != request['structure']):
            raise ValueError('The USD time control changed outside this operation; preserve the authored value.')
        kind, current, driven = self.usd_time_setting(graph, node, port)
        if kind != request['type'] or driven or normalized(current) not in (
                normalized(request['before']), normalized(request['written'])):
            raise ValueError('The USD time control changed outside this operation; preserve the authored value.')
        self.write_usd_time_setting(graph, request['graph_uuid'], node, port, kind, request['before'])

    def set_usd_time_configuration(self, graph, node, configuration, journal, expected=None):
        self.usd_time_literal(graph, node, node + '/rate', 'value', str(configuration['rate']), journal,
                              expected=expected['rate'] if expected is not None else None)
        self.usd_time_literal(graph, node, node, USD_TIME_CONFIGURATION, json.dumps(configuration, sort_keys=True), journal,
                              expected=json.dumps(expected, sort_keys=True) if expected is not None else None)

    def apply_usd_sampling(self, request, journal):
        c, graph, node = self.commands, request['graph'], request['before'].get('node')
        if self.node_uuid(graph) != request['graph_uuid'] or self.usd_time_input(
                graph, request['compound'], request['port']) != request['before']:
            raise ValueError('The USD time input changed before the control edit.')
        if node is None:
            node = self.create_usd_time(graph, request['graph_uuid'], request['before']['value'], request['configuration'], journal)
            self.perform(('link', graph, node + '.time_code', request['compound'] + '.' + request['port']), journal)
        self.set_usd_time_configuration(graph, node, request['configuration'], journal,
                                        expected=request['before'].get('configuration', request['configuration']))
        prior = ({name: control['value'] for name, control in request['before']['controls'].items()}
                 if request['before']['kind'] == 'managed' else
                 {'follow_timeline': True, 'fixed_time_code': request['before']['value']})
        for port, value in request['wanted'].items():
            self.usd_time_literal(graph, node, node, port, str(int(value)) if isinstance(value, bool) else str(value), journal,
                                  expected=prior[port])
        actual = self.usd_time_input(graph, request['compound'], request['port'])
        if actual['kind'] != 'managed' or any(actual['controls'][name]['value'] != value for name, value in request['wanted'].items()):
            raise ValueError('The native USD time controls did not verify after application.')

    def ordinary_reload_binding(self, preset, target, role):
        """Identify one connected saved-file opener for this row, including all consumers of its Stage."""
        row = target['roles'][role['id']]
        address = usd_address(row['source'])
        if not address or row['status'] != 'Connected' or target['error'] or not target['writable']:
            return None
        filename, prim = address
        graph = target['key'][0]
        openers = set()
        for part in planned_parts([target]):
            if 'usd' in role:
                if part.get('part') != role['usd'].get('target'):
                    continue
                route = part.get('usd', {}).get(role['id'], {})
                if route.get('stage') != {'kind': 'file', 'file': filename, 'proxy': None} or route.get('prim') != prim:
                    return None
                openers.add(route['opener'])
            elif usd_attribute_role(role):
                if not any(mapping['source'] == role['id'] for mapping in target_mappings(preset, part)):
                    continue
                route = part.get('usd_readers', {}).get(role['id'])
                if not route or (route['file'], route['prim']) != address:
                    return None
                openers.add(route['opener'])
            elif 'mesh' in geometry_families(role):
                for mapping in target_mappings(preset, part):
                    if mapping['source'] != role['id']:
                        continue
                    route = stock_usd_route(self.commands, graph, part['key'][1], mapping['port'])
                    if not route or (route['file'], route['prim']) != address:
                        return None
                    openers.add(route['stage'])
        if len(openers) != 1 or not os.path.isabs(filename):
            return None
        opener, = openers
        feed = self.string_feed(graph, opener, 'file')
        if (input_target_reference(self.commands, graph, opener) is not True or feed['value'] != filename
                or not self.editable_string_feed(graph, feed, opener + '.file')):
            return None
        binding = {'graph': graph, 'graph_uuid': target['graph_uuid'], 'opener': opener, 'file': filename, 'prim': prim,
                   'file_input': feed.get('name'), 'consumers': self.usd_stage_consumers(graph, opener)}
        if not self.standard_usd_open_settings(graph, opener):
            if not role.get('usd', {}).get('file_only') or feed['kind'] != 'literal':
                return None
            binding['manual_only'] = True  # Explicit camera reload preserves the artist's opener settings.
        return binding

    def usd_stage_consumers(self, graph, opener):
        return sorted(root_peers(self.commands, graph, opener, 'stage'))

    def reload_usd_reader(self, preset, target, role, binding, check_intent=None, *, on_open=False):
        request = self.usd_reader_reload_request(preset, target, role, binding, on_open=on_open)
        self.execute_usd_reload(preset, request['target'], request, check_intent)
        return request

    def usd_reader_reload_request(self, preset, target, role, binding, *, on_open=False, facts=None):
        if not binding or self.ordinary_reload_binding(preset, target, role) != binding:
            raise ValueError('The connected USD reader changed. Refresh and select it again.')
        filename, prim = usd_address(target['roles'][role['id']]['source'])
        mesh = 'usd' not in role and not usd_attribute_role(role)
        if facts is None:
            facts = self.saved_usd_inventory(filename, fresh=True, mesh_details=mesh, property_name=role.get('property'))
        if on_open and not facts['cacheable']:
            raise ValueError('The saved USD composition has unresolved layers. Check the publication and try again.')
        item = next((item for item in facts['prims'] if item['path'] == prim), None)
        if (not item or usd_attribute_role(role) and item['property_type'] != role['usd_type']
                or 'usd' in role and not usd_type_matches(item['type'], role['usd']['prim_type'])):
            raise ValueError('The connected prim or its required type changed in the saved file. Choose a compatible prim.')
        # A publication can change warnings on sibling mesh rows too. Advance only those derived from the saved file.
        target = deepcopy(target)
        mesh_roles = {source['id'] for source in preset['sources'] if 'usd' not in source and 'mesh' in geometry_families(source)}
        changed_roles = set()
        for part in planned_parts([target]):
            for mapping in target_mappings(preset, part):
                identity = mapping['source']
                if identity not in mesh_roles:
                    continue
                row = part['roles'][identity]
                pick = usd_address(row['source'])
                if row['status'] != 'Connected' or not pick or pick[0] != filename:
                    continue
                mesh_facts = facts if mesh else self.stock_usd_facts(filename)
                check = stock_usd_selection(mesh_facts, pick[1], mapping['port_type'])
                if check['topology_changes']:
                    row.update(tier='typed', note=STOCK_TOPOLOGY_NOTE)
                elif row.get('note') == STOCK_TOPOLOGY_NOTE:
                    row.pop('note')
                    row.pop('tier', None)
                changed_roles.add(identity)
        if 'parts' in target:
            for identity in changed_roles:
                target['roles'][identity] = combined_role_row([part['roles'][identity] for part in target['parts']
                                                              if identity in part['roles']])
        self.protect_usd_edit_layers([layer[0] for layer in facts['layers']], reload=True)
        request = self.usd_reload_timing(binding, facts)
        return dict(request, target=target)

    def usd_reload_request(self, preset, target, role_id, *, facts=None):
        """Observe one connected opener before either standalone or selector-confirmed reload."""
        self.preflight(preset, [target])
        role = next(role for role in preset['sources'] if role['id'] == role_id)
        parts = [part for part in planned_parts([target]) if part.get('part') == role.get('usd', {}).get('target')]
        if not role.get('usd', {}).get('file_only') or len(parts) != 1:
            raise ValueError('Choose one saved-file camera to reload.')
        part = parts[0]
        graph, compound = part['key']
        route = part['usd'][role_id]
        stage = route.get('stage') or {}
        opener = route.get('opener')
        if not opener or stage.get('kind') != 'file':
            raise ValueError('Connect a saved USD file before reloading it.')
        filename = stage['file']
        if facts is None:
            facts = self.usd_camera_facts(filename, fresh=True)
        if not any(item['path'] == route['prim'] and usd_type_matches(item['type'], 'Camera') for item in facts['prims']):
            raise ValueError('The selected Camera prim is no longer in the saved file; choose a camera again.')
        if self.string_feed(graph, opener, 'file') != {'kind': 'literal', 'value': filename}:
            raise ValueError('The opener filename has an authored driver; reload it through that driver in Bifrost.')
        binding = {'graph': graph, 'graph_uuid': part['graph_uuid'], 'opener': opener,
                   'file': filename, 'consumers': self.usd_stage_consumers(graph, opener)}
        self.protect_usd_edit_layers([layer[0] for layer in facts['layers']], reload=True)
        time_port = role['usd'].get('time')
        return self.usd_reload_timing(binding, facts, (compound, time_port) if time_port else None)

    def usd_reload_timing(self, binding, facts, selected_time=None):
        c, graph, filename = self.commands, binding['graph'], binding['file']
        rate = self.usd_sample_number(facts.get('time_codes_per_second'))
        if rate <= 0:
            raise ValueError('The saved USD file needs a positive time-code rate.')
        request = dict(binding, times=[], configuration={'version': 1, 'file': filename, 'rate': rate},
                       layer_revision=facts['layer_revision'], complete=facts['cacheable'])
        endpoints = set()
        for node in {peer.rpartition('.')[0] for peer in request['consumers']} - {'', '/'}:
            for port in query_list(c.vnnNode(graph, node, listPorts=True, inputPort=True)):
                peers = root_peers(c, graph, node, port)
                if len(peers) == 1 and peers[0].endswith('.time_code'):
                    # The connector owns this outlet only after usd_time_input verifies the adapter.
                    endpoints.add(node + '.' + port)
        if selected_time:
            endpoints.add('.'.join(selected_time))
        seen = set()
        for endpoint in sorted(endpoints):
            node, port = endpoint.rsplit('.', 1)
            snapshot = self.usd_time_input(graph, node, port)
            if snapshot['kind'] != 'managed' or snapshot['node'] in seen:
                continue
            if snapshot['configuration']['file'] != filename or not set(snapshot['consumers']) <= endpoints:
                raise ValueError('A USD time adapter is shared with another source; preserve it and review its Stage bindings.')
            seen.add(snapshot['node'])
            request['times'].append({'compound': node, 'port': port, 'before': snapshot})
        return request

    def verify_usd_reload(self, request, edited_time=None):
        if not usd_revision_matches(request['layer_revision']):
            raise ValueError('The USD file changed during reload. Try again when saving finishes.')
        graph = request['graph']
        self.check_usd_file_reload_opener(request, request['file'])
        for item in request['times']:
            if edited_time and (item['compound'], item['port']) == (edited_time['compound'], edited_time['port']):
                continue  # The normal sampling verifier checks this explicitly edited consumer.
            expected = dict(item['before'], configuration=request['configuration'])
            if self.usd_time_input(graph, item['compound'], item['port']) != expected:
                raise ValueError('The USD sampling controls changed during reload.')

    @staticmethod
    def usd_graph_handle(graph):
        from maya.api import OpenMaya as om
        selection = om.MSelectionList()
        try:
            selection.add(graph)
            return om.MObjectHandle(selection.getDependNode(0))
        except (RuntimeError, ValueError, TypeError):
            return None  # A missing graph cannot supply a known last read.

    def usd_reload_observation(self, binding, role, preset, target):
        """A first look establishes a disk baseline, without claiming Bifrost has read it."""
        filename = binding['file']
        facts = self.source_usd_facts(role, filename)
        revision = facts['layer_revision']
        key = (binding['graph_uuid'], binding['opener'])
        handle = self.usd_graph_handle(binding['graph'])
        previous = self._usd_opener_reads.get(key)
        state = 'unknown'
        if previous and handle is not None and previous[0].isValid() and previous[:2] == (handle, filename):
            if previous[2] != revision:
                state = 'changed'
            elif previous[3]:
                state = 'current'
        elif handle is not None and handle.isValid():
            self._usd_opener_reads[key] = (handle, filename, revision, False)
        held = bool(self.held_usd_layer(revision, reload=True))
        reason = ''
        try:
            if not facts['cacheable']:
                raise ValueError('The saved USD composition has unresolved layers. Check the file and try again.')
            prim = next((item for item in facts['prims'] if item['path'] == binding['prim']), None)
            if (not prim or 'usd' in role and not usd_type_matches(prim['type'], role['usd']['prim_type'])
                    or usd_attribute_role(role) and prim['property_type'] != role['usd_type']):
                raise ValueError('The connected prim or its required type changed. Choose a compatible prim.')
            if state == 'changed' and not held:
                if role.get('usd', {}).get('file_only'):
                    request = self.usd_reload_request(preset, target, role['id'], facts=facts)
                else:
                    request = self.usd_reader_reload_request(preset, target, role, binding, facts=facts)
                    self.preflight(preset, [request['target']])
                self.check_usd_file_reload_opener(request, filename)
        except (OSError, RuntimeError, ValueError) as error:
            reason = str(error)
        return state, held, revision, reason

    def usd_picker_snapshot(self, preset, target, filename):
        """Update disk-derived row qualifications only while all displayed wiring and source identities still match."""
        key = target['key']
        current = next((row for row in self.scan(preset, {key}, graph_paths=[key[0]])['targets'] if row['key'] == key), None)
        if current is None:
            return target
        expected = deepcopy(target)
        for before, now in zip([expected] + expected.get('parts', []), [current] + current.get('parts', [])):
            for identity, row in before['roles'].items():
                other = now['roles'].get(identity, {})
                objects = row['objects']
                pick = usd_address(objects[0]) if len(objects) == 1 else None
                if pick and pick[0] == filename and other.get('objects') == objects:
                    for field in ('source', 'status', 'error', 'note', 'tier'):
                        if field in other:
                            row[field] = other[field]
                        else:
                            row.pop(field, None)
        return current if expected == current else target

    def remember_usd_read(self, request, handle):
        if request['complete'] and handle is not None and handle.isValid():
            self._usd_opener_reads[(request['graph_uuid'], request['opener'])] = (handle, request['file'], request['layer_revision'], True)

    def reload_usd_camera(self, preset, target, role_id, check_intent=None, *, opening_binding=None):
        """Explicitly reread one saved-file opener and its proven native time rates, preserving every consumer wire."""
        request = self.usd_reload_request(preset, target, role_id)
        if opening_binding is not None:
            if not request['complete']:
                raise ValueError('The saved USD composition has unresolved layers. Check the publication and try again.')
            if opening_binding['file_input'] is not None or any(
                    opening_binding[key] != request[key] for key in ('graph', 'graph_uuid', 'opener', 'file', 'consumers')):
                raise ValueError('The connected camera opener changed. Refresh and select it again.')
            request['file_input'] = None  # Recheck the automatic action's standard opener settings at each write.
        return self.execute_usd_reload(preset, target, request, check_intent)

    def execute_usd_reload(self, preset, target, request, check_intent):
        def guard(action=None, recovery=False):
            if self.node_uuid(request['graph']) != request['graph_uuid']:
                raise ValueError('The graph changed before USD file reload.')
            if not recovery:
                self.preflight(preset, [target])
                self.check_usd_file_reload_opener(request, request['file'])
        handle = self.usd_graph_handle(request['graph'])
        self._apply_actions([('usd_file_reload', request)], lambda: self.verify_usd_reload(request),
                            'Reload USD file', guard, check_intent=check_intent)
        self.remember_usd_read(request, handle)
        return request

    def apply_usd_file_reload(self, request, journal):
        if not usd_revision_matches(request['layer_revision']):
            raise ValueError('The USD file changed before reload. Try again when saving finishes.')
        graph = request['graph']
        key = (request['graph_uuid'], request['opener'])
        if key in self._usd_opener_reads:
            self._usd_opener_reads[key] = (*self._usd_opener_reads[key][:3], False)
        for item in request['times']:
            if self.usd_time_input(graph, item['compound'], item['port']) != item['before']:
                raise ValueError('The USD time adapter changed before reloading.')
            self.set_usd_time_configuration(graph, item['before']['node'], request['configuration'], journal,
                                            expected=item['before']['configuration'])
        self.check_usd_file_reload_opener(request, request['file'])
        self.protect_usd_edit_layers(request['layer_revision'], reload=True)
        journal.append(('restore_usd_file_reload', request))
        # Distinct edits invalidate Bifrost's cached file read. Do not evaluate or pump events while the path is empty.
        for value in ('', request['file']):
            self.check_usd_file_reload_opener(request, request['file'] if value == '' else '')
            self.write_usd_reload_filename(request, value)

    def write_usd_reload_filename(self, request, value):
        graph = request['graph']
        if request.get('file_input'):
            self.commands.setAttr(graph + '.' + request['file_input'], value, type='string')
        else:
            with self.graph_edit(graph, request['graph_uuid']):
                self.commands.vnnNode(graph, request['opener'], setPortDefaultValues=['file', value])

    def check_usd_file_reload_opener(self, request, expected):
        c, graph, opener = self.commands, request['graph'], request['opener']
        if (self.node_uuid(graph) != request['graph_uuid']
                or c.vnnNode(graph, opener, queryTypeName=True) != STOCK_USD_NODES['stage']
                or self.usd_stage_consumers(graph, opener) != request['consumers']
                or 'file_input' in request and (input_target_reference(c, graph, opener) is not True
                                                or not self.standard_usd_open_settings(graph, opener))):
            raise ValueError('The USD opener changed before this reload write; preserve it.')
        feed = self.string_feed(graph, opener, 'file')
        if (feed['value'] != expected or feed.get('name') != request.get('file_input')
                or not self.editable_string_feed(graph, feed, opener + '.file')):
            raise ValueError('The USD filename or its driver changed during reload; preserve it.')

    def restore_usd_file_reload(self, request):
        feed = self.string_feed(request['graph'], request['opener'], 'file')
        if feed['value'] not in ('', request['file']):
            raise ValueError('The USD opener changed outside this reload; preserve it.')
        self.check_usd_file_reload_opener(request, feed['value'])
        if feed['value'] == '':
            self.write_usd_reload_filename(request, request['file'])
            self.check_usd_file_reload_opener(request, request['file'])

    def usd_stage_route(self, graph, compound, stage_port):
        """Distinguish an available file route from a Stage the graph author already controls."""
        c = self.commands
        route = {'stage_feed': None, 'opener': None, 'stage': None}
        feed = query_list(c.vnnNode(graph, compound, listConnectedNodes=True, connectedTo=stage_port))
        editable = not feed
        if len(feed) == 1:
            name = root_graph_input(c, graph, feed[0])
            route['stage_feed'] = '.' + name if name else '/' + feed[0].lstrip('/')
            node, _, output = route['stage_feed'].rpartition('.')
            if node and output == 'stage' and c.vnnNode(graph, node, queryTypeName=True) == STOCK_USD_NODES['stage']:
                file_feed = self.string_feed(graph, node, 'file')
                route.update(opener=node, stage=self.opener_stage(graph, node, file_feed))
                if route['stage'] and route['stage']['kind'] == 'file' and file_feed['kind'] != 'literal':
                    route['opener_file_driven'] = True
                editable = route['stage'] is not None or file_feed['kind'] in ('input', 'literal') and not file_feed.get('maya')
        if not editable:
            route['stage_note'] = '{} is wired from {}. Edit this Stage connection in Bifrost.'.format(
                compound + '.' + stage_port, ', '.join(feed))
        return route

    def usd_pair_route(self, graph, compound, usd):
        """The observed Stage route, prim path and optional time input of a mapped pair."""
        route = self.usd_stage_route(graph, compound, usd['stage'])
        prim = self.string_feed(graph, compound, usd['prim'])
        route.update(prim=prim['value'], prim_feed=prim)
        if 'siblings' in usd:
            route['siblings'] = {port: self.string_feed(graph, compound, port) for port in usd['siblings']}
        if route['stage_feed'] and prim['kind'] == 'node':
            route['prim_note'] = '{}.{} takes its prim path from {}. Edit that path in Bifrost.'.format(
                compound, usd['prim'], ', '.join(prim['peers']))
        if 'time' in usd:
            try:
                route['time'] = self.usd_time_input(graph, compound, usd['time'])
            except (RuntimeError, ValueError, KeyError, TypeError) as error:
                route['time'] = {'kind': 'unavailable', 'error': str(error)}
        return route

    def usd_attribute_route(self, graph, compound, port, port_type):
        """Trace a private stock reader to one input, directly or through its own success/fallback guard."""
        c = self.commands
        def peers(node, name):
            return sorted(root_peers(c, graph, node, name))

        def private_output(node, port, endpoint):
            if peers(node, port) != [endpoint]:
                return False
            pending = [port]
            while pending:
                parent = pending.pop()
                for child in query_list(c.vnnNode(graph, node, listPortChildren=parent)):
                    socket = parent + '.' + child
                    if peers(node, socket):
                        return False
                    pending.append(socket)
            return True
        destination = compound + '.' + port
        incoming = peers(compound, port)
        if len(incoming) != 1 or root_graph_input(c, graph, incoming[0]):
            return None
        node, _, output = incoming[0].rpartition('.')
        guard = None
        if output == 'output' and c.vnnNode(graph, node, queryTypeName=True) == 'BifrostGraph,Core::Logic,if':
            guard = node
            incoming = peers(guard, 'true_case')
            if (len(incoming) != 1 or root_graph_input(c, graph, incoming[0]) or not private_output(guard, 'output', destination)
                    or input_target_reference(c, graph, guard) is not True):
                return None
            node, _, output = incoming[0].rpartition('.')
            destination = guard + '.true_case'
        if (output != 'value' or c.vnnNode(graph, node, queryTypeName=True) != USD_ATTRIBUTE_READER
                or input_target_reference(c, graph, node) is not True
                or not private_output(node, 'value', destination) or peers(node, 'success') != ([guard + '.condition'] if guard else [])
                or c.vnnNode(graph, node, queryPortDataType='value') != port_type
                or c.vnnNode(graph, node, queryPortDataType='type') != port_type):
            return None
        stage = self.usd_stage_route(graph, node, 'stage')
        opener = stage['opener']
        if not opener or stage.get('stage_note') or input_target_reference(c, graph, opener) is not True:
            return None
        if not self.standard_usd_open_settings(graph, opener):
            return None
        prop = self.string_feed(graph, node, 'attribute_name')
        prim = self.string_feed(graph, node, 'prim_path')
        file = self.string_feed(graph, opener, 'file')
        if (prop['kind'] == 'node' or prop.get('maya') or not prop['value'] or prim['kind'] == 'node'
                or prim.get('maya') or file['kind'] == 'node' or file['value'] and not os.path.isabs(file['value'])):
            return None
        for feed, owner, control in ((prim, node, 'prim_path'), (file, opener, 'file')):
            if feed['value'] == '':
                raw = (c.getAttr(graph + '.' + feed['name']) if feed['kind'] == 'input' else
                       c.vnnNode(graph, owner, queryPortDefaultValues=control))
                if raw != '':
                    return None
        if not self.editable_string_feed(graph, prim, node + '.prim_path'):
            return None
        file_editable = peers(opener, 'stage') == [node + '.stage'] and self.editable_string_feed(graph, file, opener + '.file')
        if not file['value'] and not file_editable:
            return None
        return {'reader': node, 'opener': opener, 'guard': guard, 'property': prop['value'],
                'prim': prim['value'], 'file': file['value'], 'prim_feed': prim, 'file_feed': file,
                'file_editable': file_editable}

    def standard_usd_open_settings(self, graph, opener):
        """The saved-file picker inventories an unmasked, fully loaded composition."""
        query = self.commands.vnnNode
        for setting, default in (('mask', []), ('load', '0'), ('save_file', '')):
            if query(graph, opener, listConnectedNodes=True, connectedTo=setting) or query(
                    graph, opener, queryPortDefaultValues=setting) != default:
                return False
        return not query(graph, opener, listPortChildren='mask')

    def editable_string_feed(self, graph, feed, endpoint):
        if feed['kind'] == 'literal':
            return True
        if feed['kind'] != 'input' or feed.get('maya'):
            return False
        c, name = self.commands, feed['name']
        state = self.graph_ports(graph).get(name)
        plug = graph + '.' + name
        return bool(state and state['type'] == 'string' and state['direct'] and not state['external']
                    and c.getAttr(plug, settable=True) and list(state['consumers']) == [endpoint]
                    and not c.listConnections(plug, source=False, destination=True, plugs=True))

    def usd_attribute_identity(self, role, path):
        address = usd_address(path)
        if not address:
            raise ValueError('Choose a saved USD file and prim for ' + role['label'] + '.')
        filename, prim = address
        facts = self.saved_usd_inventory(filename, property_name=role['property'])
        if not any(item['path'] == prim and item['property_type'] == role['usd_type'] for item in facts['prims']):
            raise ValueError('{} needs a readable {} attribute named {} in {}.'.format(
                prim, role['usd_type'], role['property'], filename))
        return {'file': filename, 'prim': prim, 'layers': facts['layers'], 'local_layers': facts['local_layers']}

    def file_backed_usd_stages(self):
        import mayaUsd.ufe
        c = self.commands
        for proxy in query_list(c.ls(type='mayaUsdProxyShape', long=True)):
            if c.connectionInfo(proxy + '.stageCacheId', sourceFromDestination=True):
                continue  # Do not evaluate another graph's preview to inspect an artist's file-backed stage.
            stage = mayaUsd.ufe.getStage(proxy)
            if stage:
                yield stage

    def saved_usd_edits_note(self, filenames, role):
        """Match dirty layers to the selected saved compositions, including private overrides on their own stage."""
        if not filenames:
            return ''
        dirty_files, anonymous_edits = set(), set()
        try:
            if not self.commands.pluginInfo('mayaUsdPlugin', query=True, loaded=True):
                return ''
            for stage in self.file_backed_usd_stages():
                root_path, dirty = usd_stage_edits(stage)
                for layer in dirty:
                    if layer.realPath:
                        dirty_files.add(usd_layer_disk_path(layer.realPath))
                    elif root_path:
                        anonymous_edits.add(usd_layer_disk_path(root_path))
        except (ImportError, AttributeError, RuntimeError):
            return ''  # The advisory is optional when the host cannot inspect MayaUSD.
        if not dirty_files and not anonymous_edits:
            return ''
        notes = []
        for filename in filenames:
            root = usd_layer_disk_path(filename)
            if root in anonymous_edits:
                note = 'This stage has unsaved in-memory edits. ' + PUBLISH_USD_EDITS
            else:
                if root not in dirty_files:
                    if not dirty_files:
                        continue
                    try:
                        layers = self.source_usd_facts(role, filename)['layer_revision']
                    except (OSError, ValueError, RuntimeError):
                        continue  # The selector reports unreadable files separately.
                    if dirty_files.isdisjoint(usd_layer_disk_path(path) for path in layers):
                        continue
                note = 'This USD layer has unsaved edits. ' + SAVE_USD_EDITS
            notes.append(os.path.basename(filename) + ' — ' + note if len(filenames) > 1 else note)
        return '\n'.join(notes)

    def held_usd_layer(self, paths, *, reload=False):
        """Evaluating a new stock opener filename can lock a proxy's editable root and sublayers in this Maya process."""
        if not self.commands.pluginInfo('mayaUsdPlugin', query=True, loaded=True):
            return
        from pxr import Sdf
        held = {usd_layer_disk_path(path) for path in paths if reload or Sdf.Layer.Find(path)}
        if not held:
            return
        for stage in self.file_backed_usd_stages():
            for layer in stage.GetUsedLayers() if reload else stage.GetLayerStack():
                if not layer.realPath or usd_layer_disk_path(layer.realPath) not in held:
                    continue
                if reload or layer.permissionToEdit or layer.dirty:
                    return layer.realPath

    def protect_usd_edit_layers(self, paths, *, reload=False):
        layer = self.held_usd_layer(paths, reload=reload)
        if layer:
            if reload:
                raise _SharedUsdReload('USD reload is unavailable while MayaUSD has this layer open: ' + layer)
            raise ValueError('MayaUSD is using {} as an editable or unsaved layer. Publish a separate version '
                             'for this Bifrost reader.'.format(layer))

    def usd_row(self, role, route):
        """An object fed through its USD pair is Connected when its prim is in the stage's saved file with the recorded
        type; otherwise the row says what is wrong."""
        usd, prim, stage = role['usd'], route['prim'], route['stage']
        if route.get('stage_note'):
            return {'status': 'Partial', 'objects': [], 'source': None, 'stage_note': route['stage_note'],
                    'selection_observed': True, 'error': route['stage_note']}
        if route.get('prim_note'):
            return {'status': 'Partial', 'objects': [], 'source': None, 'selection_observed': True, 'error': route['prim_note']}
        if usd.get('file_only') and stage is not None and stage['kind'] != 'file':
            return {'status': 'Partial', 'objects': [], 'source': None,
                    'error': 'Choose the external USD file for this camera; preserve the current Outliner binding until selection.'}
        if not prim.startswith('/'):
            return {'status': 'Partial', 'objects': [], 'source': None,
                    'error': '{} holds {!r}, which is not a prim path such as /World/cam.'.format(usd['prim'], prim)}
        if stage is None:
            return {'status': 'Partial', 'objects': [], 'source': None, 'error': (
                '{} names {}, but no USD stage reaches {}. Select the object again.'.format(usd['prim'], prim, usd['stage']))}
        choice = usd_choice(stage['file'], prim) if stage['kind'] == 'file' else usd_stage_choice(stage['proxy'], prim)
        try:
            self.usd_pick_check(usd_pick(choice), usd['prim_type'], **({'file_only': True} if usd.get('file_only') else {}))
        except (OSError, RuntimeError, ValueError) as error:
            return {'status': 'Partial', 'objects': [choice], 'source': None, 'error': str(error)}
        return {'status': 'Connected', 'objects': [choice], 'source': choice}

    def geometry_row(self, graph, compound, role, mappings, inputs, choices, ports):
        """Connections name the source; a stored import path only records what was requested."""
        sequences = []
        for mapping in mappings:
            state = inputs[mapping['port']]
            observed = (native_input_provenance(self.commands, graph, state['exposure'], state['route']['type'], role['node_types'])
                        if state['exposure'] and state['route'] else {'state': 'unconnected'})
            bindings = sorted(observed.get('bindings', ()), key=lambda item: item.get('element_index') or 0)
            indexed = {item.get('element_index') is not None for item in bindings}
            form = (indexed <= {True} or len(bindings) == 1 if role['kind'] == 'geometry_merge'
                    else indexed <= {mapping['port_type'] != 'Object'})
            sequences.append([item.get('path') for item in bindings]
                             if observed['state'] == 'observed' and state['route']['type'] == mapping['port_type'] and form
                             else None)
        source = sequences[0] if sequences and all(value == sequences[0] for value in sequences) else None
        if source is not None and (any(path not in choices for path in source)
                                   or not collection_role(role) and len(source) != 1):
            source = None
        status = 'Partial' if any(inputs[m['port']]['incoming'] and (
            'slot_index' not in m or not inputs[m['port']]['route'] or inputs[m['port']]['route']['external_pairs'])
            for m in mappings) else 'Disconnected'
        if source is not None:
            requests = [dict(mapping, endpoint=compound + '.' + mapping['port'], current=inputs[mapping['port']]['exposure'],
                             source=(tuple(choices[path][plug_key(mapping)] for path in source) if collection_role(role)
                                     else choices[source[0]][plug_key(mapping)])) for mapping in mappings]
            assigned = self.assign_inputs(graph, ports, requests)
            if all(item['current'] == assigned[item['endpoint']] for item in requests):
                status = 'Connected'
        objects = source if source is not None else list(dict.fromkeys(
            path for sequence in sequences for path in sequence or ()))
        row = {'status': status, 'objects': list(objects),
               'source': (source if collection_role(role) else source[0]) if source is not None else None}
        if status == 'Connected' and role.get('settings'):
            exposures = [inputs[mapping['port']]['exposure'] for mapping in mappings]
            differing = [name for name in exposures if native_setting_changes(self.commands, graph, name, role['settings'])]
            if differing:
                wired_by_hand = not all(native_stored_settings(self.commands, graph, name) for name in differing)
                note = ('Fix rebuilds the hand-wired input as an import and restores its wires.' if wired_by_hand
                        else 'Fix applies the preset settings.')
                if any('slot_index' in m for m in mappings):
                    note = 'Fix applies the preset settings, using a separate import when needed to preserve the slot wiring.'
                row.update(status='Partial', note="This input's import settings differ from the preset. " + note)
        return row

    def dedicated_mesh_assignment(self, preset, assignments, inspection):
        """Resolve a single duplicate mesh target from its immediate wires. Keep every assignment for repair."""
        mesh_roles = {r['id'] for r in preset['sources'] if r.get('kind') == 'geometry_source'
                      and r.get('node_types') == ['mesh']}
        if not mesh_roles:
            return None
        slots = ambiguous_target_slots([row['key'][1] for row in assignments])
        if len(slots) != 1:
            return None
        slot, = slots
        definitions = {row['parts'][slot]['identity'] for row in assignments}
        if len(definitions) != 1 or not all(definitions):
            return None  # Interface-compatible local compounds need not be instances of the same definition.
        mappings = [m for m in target_mappings(preset, assignments[0]['parts'][slot]) if m['source'] in mesh_roles
                    and m['port_type'] == 'Object' and 'slot_index' not in m]
        if len(mappings) != 1:
            return None
        mapping, = mappings
        port = mapping['port']
        types = {b['compound']: b['type_name'] for b in inspection['boundaries'] if b.get('type_name')}
        readers = {spec['definition'] for spec in FILE_READERS.values()}
        readers.update((STOCK_USD_NODES['reader'], STOCK_USD_NODES['element']))
        preferred = None
        for row in assignments:
            part = row['parts'][slot]
            graph, node = part['key']
            state = part['inputs'][port]
            if row['error'] or state['type'] != 'Object':
                return None
            if state['exposure']:
                route = state['route']
                source = part['roles'][mapping['source']]['source']
                if (preferred is not None or not isinstance(source, str) or not source.startswith('|')
                        or not route['direct'] or route['type'] != 'Object'
                        or route['consumers'] != (node + '.' + port,)
                        or any(s.get('source_conflict') for s in row['roles'].values())):
                    return None
                try:
                    if self.commands.listConnections(graph + '.' + state['exposure'], source=False, destination=True, plugs=True):
                        return None
                except (RuntimeError, ValueError):
                    return None
                preferred = row
            else:
                producer = (state['incoming'] or '').rpartition('.')[0]
                if producer not in types or types[producer] in readers:
                    return None  # Unwired, unresolved and reader-fed instances still need an artist's choice.
        return preferred

    def scan(self, preset, chosen=(), graph_paths=None):
        # Rows for every target in each graph, from fresh reads; preflight() rescans to detect changes since display.
        if not preset:
            return {'sources': {}, 'targets': [], 'errors': []}
        c, sources = self.commands, self.sources(preset)
        targets, errors = [], []
        graphs = sorted(set(graph_paths if graph_paths is not None else
                            (graph for kind in GRAPH_TYPES for graph in query_list(c.ls(type=kind, long=True)))))
        parts = target_parts(preset) if 'targets' in preset else None
        part_sources = None  # Read once, for the first graph that needs them.
        for graph in graphs:
            try:
                if parts is not None:  # Several targets: one entry per assignment; the tab groups them by graph.
                    inspection = inspect_compound_inputs(c, graph, include_node_inputs=True)
                    ports = self.graph_ports(graph, inspection, retain_type_errors=True)
                    found = [[] for _ in parts]
                    part_sources = part_sources or [self.sources(part) for _, part in parts]
                    for boundary in inspection['compounds']:
                        for index, (entry, part) in enumerate(parts):
                            local = entry['type_name'] is None
                            if local and boundary['referenced'] is True:
                                continue
                            if not local and (boundary['referenced'] is False or boundary['type_name'] != entry['type_name']):
                                continue
                            target = self.target(part, graph, boundary['compound'], ports, part_sources[index], False, inspection)
                            if target and (target['automatic'] or local and target['referenced'] is False):
                                found[index].append(dict(target, part=entry['id']))
                    assignments = assignment_targets(preset, found)
                    if assignments:
                        lifetime = self.graph_lifetime(graph)
                        for assignment in assignments:
                            assignment['graph_lifetime'] = lifetime
                        if len(assignments) > 1:
                            preferred = self.dedicated_mesh_assignment(preset, assignments, inspection)
                            if preferred is not None:
                                preferred['dedicated_mesh'] = True  # Rescanned with the row before Connect.
                    targets.extend(assignments)
                    continue
                if preset['target']['kind'] == 'graph':
                    ports = self.graph_ports(graph, boundary_only=True, retain_type_errors=True)
                    target = self.target(preset, graph, '/', ports, sources, (graph, '/') in chosen)
                    if target:
                        targets.append(target)
                    continue
                inspection = inspect_compound_inputs(c, graph, include_node_inputs=True)
                ports = self.graph_ports(graph, inspection, retain_type_errors=True)
                for boundary in inspection['compounds']:
                    compound = boundary['compound']
                    target = self.target(preset, graph, compound, ports, sources, (graph, compound) in chosen, inspection)
                    if target:
                        targets.append(target)
            except (RuntimeError, ValueError) as error:
                errors.append('{}: {}'.format(graph, error))
        return {'sources': sources, 'targets': targets, 'errors': errors}

    def _scan_target_rows(self, preset, targets, *, chosen=True):
        """Recheck affected graphs. Source discovery and cycle checks still cover dependencies outside them."""
        keys = {target['key'] for target in targets}
        rows = self.scan(preset, keys if chosen else (), graph_paths={graph for graph, _ in keys})['targets']
        return {row['key']: row for row in rows}

    def preflight(self, preset, targets):
        if not targets:
            raise ValueError('Select at least one target.')
        current = self._scan_target_rows(preset, targets)
        for target in targets:
            if current.get(target['key']) != target:
                raise ValueError('The scene changed since display. Refresh and try again.')
            if target['error']:
                raise ValueError(target['error'])
            if not target['writable']:
                raise ValueError('The target graph is locked or referenced: ' + target['key'][0])
            # A name clash during scene load leaves a graph read-only, and then some edits silently do nothing.
            if self.commands.vnnCompound(target['key'][0], '/', queryIsEditable=True) is False:
                raise ValueError('Bifrost opened this graph read-only, usually after a name clash while the scene '
                                 'loaded. Restart Maya, then open the scene again: ' + target['key'][0])

    def check_output_cycles(self, requests, trace_values=False, dag_ancestors=False):
        """Conservative root-node and DG reachability; no producer internals or values."""
        c = self.commands

        def reachable(edges, start, goal):
            pending, seen = [start], set()
            while pending:
                current = pending.pop()
                if current == goal:
                    return True
                if current not in seen:
                    seen.add(current)
                    pending.extend(edges.get(current, ()))
            return False

        dg_edges, dg_additions, pending, visited = {}, [], [], set()
        for graph, items in requests.items():
            local = [(output_address(item['source']), item) for item in items if output_address(item['source'])]
            if local:
                inspection = inspect_compound_inputs(c, graph, include_node_inputs=True)
                if not inspection['compounds_known'] or any(not boundary['inputs_known'] for boundary in inspection['boundaries']):
                    raise ValueError('Cannot inspect the graph dependencies before connecting an output.')
                destinations = {item['endpoint'] for item in items}
                edges = {}
                for boundary in inspection['boundaries']:
                    for input_row in boundary['inputs']:
                        if not input_row['connections_known']:
                            raise ValueError('An unresolved input prevents output cycle checking.')
                        if input_row['endpoint'] in destinations:
                            continue
                        for occurrence in input_row['contributions']:
                            for ref in occurrence['sources']:
                                if ref['kind'] == 'root_node':
                                    edges.setdefault(ref['node'], set()).add(boundary['compound'])
                                elif ref['kind'] != 'graph_input':
                                    raise ValueError('An unresolved source prevents output cycle checking.')
                for address, item in local:
                    edges.setdefault(address[1], set()).add(item['endpoint'].split('.', 1)[0])
                if any(reachable(edges, item['endpoint'].split('.', 1)[0], address[1]) for address, item in local):
                    raise ValueError('This output connection would create a Bifrost dependency cycle.')
            for item in items:
                sources = item['source'] if isinstance(item['source'], tuple) else (item['source'],)
                for source in sources:
                    if not isinstance(source, str) or output_address(source):
                        continue
                    node = source.split('.', 1)[0]
                    if trace_values or c.nodeType(node) in GRAPH_TYPES:
                        dg_additions.append((self.node_uuid(node), self.node_uuid(graph)))
                        pending.append(node)
        while pending:
            node = pending.pop()
            identity = self.node_uuid(node)
            if identity in visited:
                continue
            visited.add(identity)
            if len(visited) > 2048:
                raise ValueError('The source dependency inventory exceeds the safe inspection limit.')
            # Maya otherwise substitutes a DAG shape's parent transform, losing the actual graph dependency.
            for parent in native_source_names(c.listConnections(node, source=True, destination=False,
                    plugs=False, fullNodeName=True, shapes=True, skipConversionNodes=False)):
                dg_edges.setdefault(self.node_uuid(parent), set()).add(identity)
                pending.append(parent)
            if dag_ancestors and c.objectType(node, isAType='dagNode'):
                for path in query_list(c.ls(node, long=True, allPaths=True)):
                    parent = path.rsplit('|', 1)[0]
                    if parent:
                        dg_edges.setdefault(self.node_uuid(parent), set()).add(identity)
                        pending.append(parent)
        for source, destination in dg_additions:
            dg_edges.setdefault(source, set()).add(destination)
        if any(reachable(dg_edges, destination, source) for source, destination in dg_additions):
            raise ValueError('This output connection would create a Maya dependency cycle.')

    def render_settings_row(self, graph, mappings, inputs):
        """Recognize one live owned bridge by its physical outlets, including renamed graphs and nodes."""
        c, found = self.commands, []
        owned = set(render_settings_nodes(c))
        for mapping in mappings:
            state = inputs[mapping['port']]
            source = c.connectionInfo(graph + '.' + state['exposure'], sourceFromDestination=True) if state['exposure'] else ''
            node, _, attribute = source.partition('.')
            if node not in owned:
                return None
            if attribute != mapping['attribute'] or state['type'] != mapping['port_type']:
                return {'status': 'Partial', 'objects': [], 'source': None}
            found.append(node)
        if not found or len(set(found)) != 1:
            return None
        try:
            render_settings_snapshot(c, found[0])
            missing_initializer = bool(self.render_bootstrap_plan())
        except ValueError as error:
            return {'status': 'Partial', 'objects': [], 'source': None, 'error': str(error)}
        choice = render_settings_choice(c, found[0])
        if choice and missing_initializer:
            return {'status': 'Partial', 'objects': [choice], 'source': choice,
                    'note': 'The Render Settings scene initializer is missing. Fix restores it for the next scene open.'}
        return {'status': 'Connected' if choice else 'Partial', 'objects': [choice] if choice else [], 'source': choice}

    def render_settings_plan(self, choice, pending):
        c = self.commands
        if choice in pending:
            return pending[choice]
        node = next((node for node in render_settings_nodes(c) if render_settings_choice(c, node) == choice), None)
        if node is None:
            node, number = 'dsRenderSettings', 1
            while c.objExists(node) or any(item['node'] == node for item in pending.values()):
                number += 1
                node = 'dsRenderSettings' + str(number)
            action = ('render_settings', {'node': node, 'choice': choice})
        else:
            action = None
        pending[choice] = {'node': node, 'action': action,
                           'snapshot': render_settings_snapshot(c, node) if action is None else None}
        return pending[choice]

    def render_bootstrap_plan(self):
        c = self.commands
        for node in query_list(c.ls(type='script')):
            if (c.attributeQuery(RENDER_MARKER, node=node, exists=True)
                    and c.getAttr(node + '.' + RENDER_MARKER) == 1):
                # Row inspection must leave Maya's undo queue intact. Read the stored attributes directly.
                if (c.getAttr(node + '.before') in (RENDER_BOOTSTRAP, LEGACY_RENDER_BOOTSTRAP)
                        and c.getAttr(node + '.scriptType') == 1 and c.getAttr(node + '.sourceType') == 1):
                    return []
                raise ValueError('The render-settings scene initialization script was edited: ' + node)
        node, number = 'dsRenderSettingsInitialize', 1
        while c.objExists(node):
            number += 1
            node = 'dsRenderSettingsInitialize' + str(number)
        return [('render_bootstrap', node)]

    def create_render_settings(self, request, journal):
        c, node = self.commands, request['node']
        if c.objExists(node):
            raise ValueError('The render-settings node name is no longer available: ' + node)
        made = c.createNode('network', name=node)
        journal.append(('remove_render_node', made, self.node_uuid(made)))
        if made != node:
            raise ValueError('Maya changed the reserved render-settings node name.')
        c.addAttr(node, longName=RENDER_MARKER, attributeType='long', defaultValue=1)
        c.setAttr(node + '.' + RENDER_MARKER, lock=True)
        for attribute in ('file', 'prim'):
            c.addAttr(node, longName=attribute, dataType='string')
        for attribute in RENDER_FIELDS:
            c.addAttr(node, longName=attribute, attributeType='double' if attribute == 'deviceAspectRatio' else 'long')
        pick = usd_pick(request['choice'])
        if pick['kind'] == 'stage':
            c.connectAttr(pick['proxy'] + '.filePath', node + '.file')
        else:
            c.setAttr(node + '.file', pick['file'], type='string')
        c.setAttr(node + '.prim', pick['prim'], type='string')
        refresh_render_settings(c, node, derived=False)

    def mapped_usd_fallbacks(self, target, reference_cache):
        """Only a pair on this target can protect its mapped Maya inputs."""
        graph, compound = target['key']
        try:
            pins = self.commands.vnnNode(graph, compound, listPorts=True, inputPort=True) or ()
            types = {p: self.commands.vnnNode(graph, compound, queryPortDataType=p) for p in pins}
        except (RuntimeError, ValueError):
            return {}
        routes = discover_usd_inputs(self.commands, graph, compound, types, inspect_fallbacks=True,
                                     reference_cache=reference_cache)
        return {(r['stage'], r['prim']): r['fallback_inputs'] for r in routes}

    def plan(self, preset, targets, source_paths=None, role_id=None, usd_sampling=None, usd_reload=False):
        """Choose desired inputs, then diff both layers; None sources means break."""
        self.preflight(preset, targets)
        # 1. Requests that ride along with this change: a USD file reload and sampling-time edits.
        reload_request = None
        if usd_reload:
            if (usd_reload is not True or len(targets) != 1 or role_id is None or source_paths is None
                    or source_paths.get(role_id) != targets[0]['roles'][role_id]['source']):
                raise ValueError('Use selection to connect the camera before reloading its saved file.')
            reload_request = self.usd_reload_request(preset, targets[0], role_id)
        time_request = self.usd_sampling_plan(preset, targets, source_paths, role_id, usd_sampling)
        if reload_request and time_request and time_request['before']['kind'] == 'managed':
            time_request['before']['configuration'] = deepcopy(reload_request['configuration'])
        c, graphs, requests, resolved, source_identities, unwire = self.commands, {}, {}, {}, {}, {}
        roles = {role['id']: role for role in preset['sources']}
        render_bindings, reader_actions, reader_controls = {}, [], {}
        geometry_actions, geometry_cycles = [], {}
        fallback_references = {}
        graph_target = preset_target_kind(preset) == 'graph'
        # 2. What each mapped input of each target instance should receive; an assignment row plans each instance.
        for target in planned_parts(targets):
            graph, compound = target['key']
            if graph not in graphs:
                graphs[graph], requests[graph] = self.graph_ports(graph, boundary_only=True) if graph_target else self.graph_ports(graph), []
            fallbacks = None
            for mapping in target_mappings(preset, target):
                if role_id is not None and mapping['source'] != role_id:
                    continue
                role = roles[mapping['source']]
                ordered = target['inputs'][mapping['port']].get('ordered')
                requested = source_paths.get(role['id']) if source_paths is not None else None
                native_array = False
                if ordered and ordered['exposure'] and isinstance(requested, (list, tuple)) and requested:
                    exposure = ordered['exposure']
                    existing = {entry['path'] for entry in ordered['entries']}
                    native_array = (all(isinstance(path, str) and path in existing for path in requested)
                                    and len(set(requested)) == len(requested)
                                    and set(graphs[graph][exposure]['consumers']) == {compound + '.' + mapping['port']}
                                    and not query_list(c.listConnections(graph + '.' + exposure, source=False,
                                                                         destination=True, plugs=True)))
                if ordered and not native_array:
                    endpoint = compound + '.' + mapping['port']
                    paths = requested
                    if source_paths is not None and (not isinstance(paths, (list, tuple)) or not paths):
                        raise ValueError('Select at least one geometry source, or use Break Connection.')
                    paths = list(paths or ())
                    identity = self.source_identity(preset, role, paths)
                    source_identities[role['id']] = identity
                    plugs = identity['plugs'][plug_key(mapping)]
                    geometry_cycles.setdefault(graph, []).append({'endpoint': endpoint,
                        'source': tuple(plug for plug in plugs if not usd_address(plug))})
                    if (ordered.get('displaced_children') or paths != [entry['path'] for entry in ordered['entries']]
                            or any(entry['error'] for entry in ordered['entries'])):
                        geometry_actions.append(('geometry_elements', graph, target['graph_uuid'], endpoint,
                                                 mapping, role, ordered, paths, identity))
                    continue
                if usd_attribute_role(role):
                    route = target['usd_readers'][role['id']]
                    filename, prim = route['file'], ''
                    if source_paths is not None:
                        choice = self.usd_attribute_identity(role, source_paths.get(role['id']))
                        source_identities[role['id']] = choice
                        filename, prim = choice['file'], choice['prim']
                    if filename != route['file'] and not route['file_editable']:
                        raise ValueError('The USD opener filename is driven or shared. Choose a prim in its current file '
                                         'or give this reader a private editable opener in Bifrost.')
                    if filename != route['file']:
                        self.protect_usd_edit_layers(choice['local_layers'])
                    for field, wanted in (('file', filename), ('prim', prim)):
                        if route[field] != wanted:
                            feed = route[field + '_feed']
                            if feed['kind'] == 'input':
                                reader_controls.setdefault(graph, set()).add(feed['name'])
                            after = deepcopy(route)
                            after[field] = after[field + '_feed']['value'] = wanted
                            reader_actions.append(('usd_attribute_edit', graph, target['graph_uuid'], compound,
                                                   mapping['port'], mapping['port_type'], field, route, after))
                            route = after
                    continue
                source, picked, render_dependencies = None, None, None
                if source_paths is not None:
                    path = source_paths.get(mapping['source'])
                    role = roles[mapping['source']]
                    if takes_geometry_sources(role) or file_role(role):
                        picked = 'file' if file_address(path) else 'usd' if takes_geometry_sources(role) and usd_address(path) else None
                        if file_role(role) and picked != 'file':
                            raise ValueError('Select a file for ' + role['label'] + '.')
                    elif path_role(preset, role) and file_address(path):
                        picked = 'path'  # Its path becomes the graph input's value; nothing in Maya feeds it.
                    if 'usd' in roles[mapping['source']] and usd_pick(path):
                        # Prove the fallback on this instance, even for presets captured from a different graph.
                        if mapping['source'] not in source_identities:
                            source_identities[mapping['source']] = self.source_identity(preset, roles[mapping['source']], path)
                        pair = role['usd']
                        exposure = target['inputs'][mapping['port']]['exposure']
                        if (pair.get('target') == target.get('part')
                                and graphs[graph].get(exposure, {}).get('external_pairs')):
                            if fallbacks is None:
                                fallbacks = self.mapped_usd_fallbacks(target, fallback_references.setdefault(graph, {}))
                            if mapping['port'] in fallbacks.get((pair['stage'], pair['prim']), ()):
                                continue
                        unwire.setdefault(graph, []).append({'endpoint': compound + '.' + mapping['port'],
                                                             'current': exposure})
                        continue
                    if path is None or ((not collection_role(roles[mapping['source']])
                                         or geometry_role(roles[mapping['source']])) and not path):
                        raise ValueError('Select a source for ' + roles[mapping['source']]['label'] + '.')
                    if collection_role(roles[mapping['source']]) and not picked and not isinstance(path, (list, tuple)):
                        raise ValueError('Confirm an ordered value selection, including an explicit empty selection.')
                    if graph_target and collection_role(roles[mapping['source']]) and not path:
                        raise ValueError('For an empty graph-input array, select an existing array output.')
                    identity = mapping['source']
                    if identity not in source_identities:
                        # Same-path replacements must invalidate the plan before apply.
                        source_identities[identity] = self.source_identity(preset, roles[identity], path)
                    if render_settings_role(role) and usd_pick(path):
                        source = self.render_settings_plan(path, render_bindings)['node'] + '.' + mapping['attribute']
                        pick = usd_pick(path)
                        render_dependencies = ['defaultResolution.' + mapping['attribute']]
                        if pick['proxy']:
                            render_dependencies.append(pick['proxy'] + '.filePath')
                    else:
                        source = source_identities[identity]['plugs'][plug_key(mapping)]
                    resolved[(mapping['source'], plug_key(mapping))] = source
                old, role = target['inputs'][mapping['port']], roles[mapping['source']]
                families = geometry_families(role) if takes_geometry_sources(role) else []
                identity = source_identities.get(mapping['source'], {})
                # A native locator path supplies its world matrix. Other attributes require exact plug wiring.
                value_input = (not graph_target and not picked and role.get('provider', 'maya') == 'maya'
                               and ('nodes' in role or role.get('kind') in ('value_source', 'value_collection', 'matrix_collection')))
                selection = (source_paths or {}).get(mapping['source'])
                source_group = ('ordered', *selection) if isinstance(selection, (list, tuple)) else ('object', selection)
                matrix_paths = ()
                if value_input and source and mapping['attribute'] == 'worldMatrix[0]':
                    plugs = source if isinstance(source, tuple) else (source,)
                    if (all(isinstance(plug, str) and plug.startswith('|') and plug.endswith('.worldMatrix[0]')
                            for plug in plugs) and len(set(plugs)) == len(plugs)):
                        nodes = tuple(plug.rsplit('.', 1)[0] for plug in plugs)
                        if all(c.nodeType(node) in ('transform', 'joint') and
                               all(c.nodeType(shape) == 'locator' for shape in query_list(
                                   c.listRelatives(node, shapes=True, noIntermediate=True, fullPath=True)))
                               and not re.search(r'[\s*?\[\]{};=.\\]', node) for node in nodes):
                            matrix_paths = nodes
                requests[graph].append(dict(mapping, endpoint=compound + '.' + mapping['port'],
                    source=source, current=old['exposure'], incoming=old['incoming'],
                    value_input=value_input, matrix_paths=matrix_paths, source_group=source_group,
                    slot_layout=old.get('slot_layout'),
                    array_route=None if graph_target else old.get('array_route'),
                    # A Maya mesh or curve imports; a USD prim or a file goes through a stock reader instead.
                    family=None if picked or not families else (
                        native_family(source) if isinstance(source, str) and len(families) > 1 else families[0]),
                    settings=role.get('settings'), stock=picked == 'usd' or source_paths is None and stock_usd_role(role)
                    and not (old['incoming'] or '').startswith('.'), reader=picked == 'file',
                    merged=role.get('kind') == 'geometry_merge', check=identity.get('check'), file=identity.get('file'),
                    path=identity.get('path') if picked == 'path' else None, takes_path=path_role(preset, role),
                    render_dependencies=render_dependencies))

        create, unlink, disconnect, connect, link, values = [], [], [], [], [], []
        slot_layouts = {}
        for graph, items in requests.items():
            ports, scope = graphs[graph], {item['endpoint'] for item in items}
            slot_edits = []
            # 3. Break: unwire each input and release graph inputs nothing else uses.
            if source_paths is None:
                used = {item['current'] for item in items if item['current']}
                paths = {item['current'] for item in items if item['current'] and item['takes_path']}
                empty_ports = set()
                for item in items:
                    if graph_target:
                        continue  # The boundary itself is the target; keep every internal edge.
                    if 'slot_index' in item:
                        current = item['current']
                        desired = item['incoming']
                        # Keep the Bifrost child edge in place. An outside reader must keep its original Maya mesh.
                        shared_source = current and ports[current]['external_pairs'] and (
                            set(ports[current]['consumers']) - scope or query_list(c.listConnections(
                                graph + '.' + current, source=False, destination=True, plugs=True)))
                        if desired and (not current or shared_source):
                            base = item['graph_port'] + '_empty'
                            name, number = base, 1
                            while (name in empty_ports or c.objExists(graph + '.' + name)
                                   or name in query_list(c.vnnCompound(graph, '/', listPorts=True))):
                                number += 1
                                name = base + str(number)
                            create.append(('create_port', graph, name, 'Object', self.input_group(graph, ports)))
                            empty_ports.add(name)
                            desired = '.' + name
                        slot_edits.append((item, desired))
                        continue
                    if item['array_route'] and item['incoming']:
                        unlink.append(('array_route', graph, item['array_route'], None))
                        for occurrence in item['array_route']['contributions']:
                            scope.add(occurrence['endpoint'])
                            used.update(ref['port'] for ref in occurrence['sources'] if ref['kind'] == 'graph_input')
                    elif item['incoming']:
                        unlink.append(('unlink', graph, item['incoming'], item['endpoint']))
                geometry = {item['current'] for item in items if item['family']}
                for name in sorted(used):
                    outside_maya = query_list(c.listConnections(graph + '.' + name, source=False, destination=True, plugs=True))
                    if graph_target and outside_maya:
                        raise ValueError('This graph input has an outside Maya consumer; disconnect cannot isolate the graph boundary.')
                    if graph_target or not outside_maya and not (set(ports[name]['consumers']) - scope):
                        if ports[name]['type'] in ('Math::float4x4', 'Math::double4x4', MATRIX_ARRAY, 'array<Math::double4x4>') and any(
                                item.get('value_input') and item['current'] == name for item in items):
                            if native_stored_settings(c, graph, name).get('path'):
                                values.append(('value_path', graph, name, ''))
                        if name in geometry:
                            if ports[name]['external_pairs']:
                                disconnect.append(('native_sources', graph, name, ports[name]['external_pairs'], ()))
                        elif array_element_type(ports[name]['type']) and ports[name].get('array_sources') is not None:
                            disconnect.append(('array_sources', graph, name, ports[name]['array_sources'], ()))
                        else:
                            disconnect.extend(('disconnect', source, destination)
                                              for source, destination in ports[name]['external_pairs'])
                        if name in paths and self.string_value(graph, name):
                            # A path left on the input would read as a picked file, so it is emptied too.
                            values.append(('string_value', graph, name, ''))
                self.plan_mesh_slots(graph, slot_edits, link, slot_layouts)
                continue

            # 4. Inputs a USD pick takes over: detach their Maya plugs, unless something else reads them.
            detached = {}
            for item in unwire.get(graph, ()):
                detached.setdefault(item['current'], set()).add(item['endpoint'])
            for name, endpoints in detached.items():
                if name not in ports:
                    continue
                state = ports[name]
                if set(state['consumers']) - endpoints or query_list(c.listConnections(
                        graph + '.' + name, source=False, destination=True, plugs=True)):
                    continue
                if array_element_type(state['type']) and state.get('array_sources'):
                    disconnect.append(('array_sources', graph, name, state['array_sources'], ()))
                elif not array_element_type(state['type']):
                    disconnect.extend(('disconnect', source, destination) for source, destination in state['external_pairs'])
            # 5. Assign graph-input names, then add the create, wire and value actions.
            external_items = [item for item in items if not output_address(item['source'])
                              and not item['stock'] and not item['reader']]
            if graph_target and len(external_items) != len(items):
                raise ValueError('Graph inputs require external sources, not an internal producer output.')
            assigned = ({item['endpoint']: item['port'] for item in items} if graph_target else
                        self.assign_inputs(graph, ports, external_items, reserved=reader_controls.get(graph, ())))
            if not graph_target:
                # Several new scalar attributes of one object share its fallback group, including a matrix.
                fields = {}
                for item in external_items:
                    if item['value_input'] and assigned[item['endpoint']] not in ports and not array_element_type(item['port_type']):
                        fields.setdefault(item['source_group'], set()).add(item['attribute'])
                replacements = {}
                reserved_names = set(reader_controls.get(graph, ()))
                for item in external_items:
                    if not item['family'] and (not item['matrix_paths'] or len(fields.get(item['source_group'], ())) > 1):
                        reserved_names.add(assigned[item['endpoint']])
                for item in external_items:
                    alias = assigned[item['endpoint']]
                    if alias in ports:
                        continue
                    if not array_element_type(item['port_type']) and len(fields.get(item['source_group'], ())) > 1:
                        item['matrix_paths'] = ()
                    if item['family'] or item.get('matrix_paths'):
                        stem = ('transform' if item.get('matrix_paths') else
                                'mesh' if item['family'] == 'mesh' else 'strands')
                        if alias not in replacements:
                            replacements[alias] = numbered_input_name(c, graph, stem,
                                reserved_names | set(replacements.values()))
                        assigned[item['endpoint']] = replacements[alias]
            if graph_target and any(query_list(c.listConnections(graph + '.' + item['port'], source=False, destination=True, plugs=True))
                    and not self.has_source(graph, item['port'], ports.get(item['port']), item['source']) for item in items):
                raise ValueError('This graph input has an outside Maya consumer; sampling cannot isolate the graph boundary.')
            desired, claimed = {}, set()
            for item in items:
                if item['stock'] or item['reader']:
                    action = (self.stock_usd_action(graph, item, item['check'], claimed) if item['stock']
                              else self.file_reader_action(graph, item, claimed))
                    if action:
                        link.append(action)
                    name = item['current']  # A Maya import this replaces stops importing, unless another input uses it.
                    if action and name in ports and ports[name]['external_pairs'] and not (
                            set(ports[name]['consumers']) - {item['endpoint']}):
                        disconnect.append(('native_sources', graph, name, ports[name]['external_pairs'], ()))
                    continue
                address = output_address(item['source'])
                if address:
                    if address[0] != graph:
                        raise ValueError('For another graph, select an already exposed graph output.')
                    incoming = address[1] + '.' + address[2]
                    if item['array_route']:
                        if self.array_edges(item['array_route']) != [(incoming, item['endpoint'])]:
                            link.append(('array_route', graph, item['array_route'], incoming))
                    elif item['incoming'] != incoming:
                        if item['incoming']:
                            unlink.append(('unlink', graph, item['incoming'], item['endpoint']))
                        link.append(('link', graph, incoming, item['endpoint']))
                    continue
                name = assigned[item['endpoint']]
                desired[name] = item
                if graph_target:
                    continue
                if 'slot_index' in item:
                    slot_edits.append((item, '.' + name))
                    continue
                if item['incoming'] != '.' + name:
                    if item['array_route']:
                        link.append(('array_route', graph, item['array_route'], '.' + name))
                        continue
                    if item['incoming']:
                        unlink.append(('unlink', graph, item['incoming'], item['endpoint']))
                    link.append(('link', graph, '.' + name, item['endpoint']))
            self.plan_mesh_slots(graph, slot_edits, link, slot_layouts)
            group = None
            for name, item in desired.items():
                state = ports.get(name)
                if item['family']:
                    (connect if state else create).extend(self.native_actions(graph, name, state, item, ports))
                    continue
                if state is None:
                    if item['value_input']:
                        create.append(('create_port', graph, name, item['port_type'], None, item['matrix_paths'], item['source_group']))
                    else:
                        if group is None:
                            group = self.input_group(graph, ports)
                        create.append(('create_port', graph, name, item['port_type'], group))
                stored = native_stored_settings(c, graph, name) if item['matrix_paths'] and state is not None else {}
                if item['matrix_paths'] and (state is None or 'path' in stored):
                    wanted = native_path_value(item['matrix_paths'])
                    if state is None or stored.get('path') != wanted:
                        values.append(('value_path', graph, name, wanted))
                if item['path'] is not None:  # A picked file: the Maya wire comes off and the path is the value.
                    if state:
                        disconnect.extend(('disconnect', source, destination) for source, destination in state['external_pairs'])
                    if state is None or self.string_value(graph, name) != item['path']:
                        values.append(('string_value', graph, name, item['path']))
                    continue
                if not self.has_source(graph, name, state, item['source']):
                    if isinstance(item['source'], tuple):
                        connect.append(('array_sources', graph, name,
                                        state['array_sources'] if state else (), item['source']))
                        continue
                    if state:
                        if array_element_type(state['type']) and state.get('array_sources'):
                            disconnect.append(('array_sources', graph, name, state['array_sources'], ()))
                        else:
                            disconnect.extend(('disconnect', source, destination) for source, destination in state['external_pairs'])
                    connect.append(('connect', item['source'], graph + '.' + name))

        # 6. Order the actions, then refuse cycles and locked inputs.
        render_actions = [binding['action'] for binding in render_bindings.values() if binding['action']]
        bootstrap = self.render_bootstrap_plan() if render_bindings else []
        actions = render_actions + create + unlink + disconnect + connect + values + link + reader_actions + self.plan_usd_pairs(
            preset, targets, source_paths, role_id, source_identities, graphs)
        if geometry_cycles:
            self.check_output_cycles(geometry_cycles, trace_values=True)
        actions += geometry_actions + bootstrap
        if time_request:
            for kind, *arguments in actions:
                if kind == 'usd_pairs' and arguments[0]['graph'] == time_request['graph']:
                    for pair in arguments[0]['pairs']:
                        if pair['compound'] == time_request['compound']:
                            pair.pop('time_configuration', None)  # The control action owns this rate update and its before-state.
            actions.append(('usd_sampling', time_request))
        if reload_request:
            for kind, *arguments in actions:
                if kind == 'usd_pairs' and arguments[0]['graph'] == reload_request['graph']:
                    for pair in arguments[0]['pairs']:
                        pair.pop('time_configuration', None)  # Reload already updates these shared native rates.
            actions.insert(0, ('usd_file_reload', reload_request))
        if source_paths is not None and any(value_role(role) for role in roles.values()):
            # A USD reader's nodes are new or already upstream of this input, and a path is a value; only a Maya or
            # Bifrost source's neighbors can form a cycle.
            self.check_output_cycles({graph: [dict(item, source=source) for item in items
                                              if not item['stock'] and not item['reader'] and item['path'] is None
                                              for source in (item['render_dependencies'] or [item['source']])]
                                      for graph, items in requests.items()},
                                     trace_values=any(value_role(role) and
                (not matrix_collection(role) or 'provider' in role) for role in roles.values()))
        for action in disconnect + connect + values:
            destination = (action[1] + '.' + action[2] if action[0] in ('array_sources', 'native_sources', 'native_settings',
                                                                         'native_convert', 'native_regrow', 'string_value', 'value_path')
                           else action[2])
            if c.objExists(destination) and c.getAttr(destination, lock=True):
                raise ValueError('The mapped graph input is locked: ' + destination)
        result = {'targets': deepcopy(targets), 'sources': deepcopy(source_paths), 'role': role_id,
                  'source_identities': source_identities, 'resolved': resolved, 'actions': actions}
        if slot_layouts:
            result['slot_layouts'] = slot_layouts
        if render_bindings:
            result['render_bindings'] = {choice: binding['snapshot'] for choice, binding in render_bindings.items()}
        if usd_sampling is not None:
            result.update(usd_sampling=deepcopy(usd_sampling), usd_time_request=time_request)
        if reload_request:
            result.update(usd_reload=True, usd_reload_request=reload_request)
        return result

    def plan_usd_pairs(self, preset, targets, source_paths, role_id, identities, graph_inputs):
        """Plan one edit per graph and only one Stage write per compound input."""
        payloads, prim_writes = {}, {}

        def plan_pair(target, role, route, pick, edit_stage, clear_stage):
            graph, compound = target['key']
            path = source_paths.get(role['id']) if source_paths is not None else None
            if pick and role['usd'].get('file_only') and pick['kind'] != 'file':
                raise ValueError('This camera role requires a saved USD file.')
            if source_paths is not None and pick is None and usd_object_role(role) and not role['usd'].get('optional'):
                raise ValueError('Select a USD prim for ' + role['label'] + '.')
            if route.get('stage_note'):
                raise ValueError(route['stage_note'])
            if pick:
                if role['id'] not in identities:
                    identities[role['id']] = self.source_identity(preset, role, path)
                stage, wanted = {'kind': pick['kind'], 'file': pick['file'], 'proxy': pick['proxy']}, pick['prim']
                time_configuration = (self.usd_time_metadata(pick['file'])
                                      if pick['kind'] == 'file' and route.get('time', {}).get('kind') == 'managed' else None)
                if (route['stage'] == stage and route['prim'] == wanted
                        and (time_configuration is None or time_configuration == route['time']['configuration'])):
                    return
            else:
                stage, wanted = None, ''
                if not clear_stage and route.get('prim_note'):
                    raise ValueError(route['prim_note'])
                if not route['prim'] and (not clear_stage or not route['stage_feed']):
                    return
            feed, port = route['prim_feed'], compound + '.' + role['usd']['prim']
            if route['prim'] != wanted and feed['kind'] == 'node':
                raise ValueError('A node inside the graph feeds {}, so the connector cannot set its prim path.'.format(port))
            if route['prim'] != wanted and feed['kind'] == 'input' and feed['maya']:
                raise ValueError('{} takes its prim path from {}, so the connector cannot set it.'.format(port, feed['maya']))
            if route['prim'] != wanted and feed['kind'] == 'input':
                writes = prim_writes.setdefault((graph, feed['name']), {})
                writes[port] = (route['prim'], wanted)
            payload = payloads.setdefault(graph, {'graph': graph, 'graph_uuid': target['graph_uuid'], 'pairs': []})
            payload['pairs'].append({'compound': compound, 'stage_port': role['usd']['stage'],
                                     'prim_port': role['usd']['prim'], 'stage': stage, 'clear_stage': clear_stage,
                                     'stage_feed': route['stage_feed'], 'opener': route['opener'],
                                     'prim': wanted, 'prim_feed': feed})
            if stage is not None and not role['usd'].get('read_only', True):
                payload['pairs'][-1]['read_only'] = False
            if stage is not None and (not edit_stage or route.get('stage') == stage):
                payload['pairs'][-1]['stage_locked'] = True
            if 'time' in role['usd']:
                payload['pairs'][-1].update(time=deepcopy(route.get('time')), time_port=role['usd']['time'])
                if pick and time_configuration is not None and time_configuration != route['time']['configuration']:
                    payload['pairs'][-1]['time_configuration'] = time_configuration

        for target in planned_parts(targets):
            groups = {}
            for role in preset['sources']:
                usd = role.get('usd')
                route = target.get('usd', {}).get(role['id'])
                if usd and route is not None and usd.get('target') == target.get('part'):
                    groups.setdefault(usd['stage'], []).append((role, route))
            for choices in groups.values():
                active = [(role, route) for role, route in choices if role_id is None or role['id'] == role_id]
                if not active:
                    continue
                selected = {role['id']: usd_pick(source_paths.get(role['id'])) for role, _ in active} if source_paths else {}
                clear = self.shared_usd_stage_may_clear(choices, active, selected, connecting=source_paths is not None)
                stage_owner = next((role['id'] for role, _ in active if selected.get(role['id'])),
                                   active[0][0]['id'] if clear else None)
                for role, route in active:
                    owns_stage = role['id'] == stage_owner
                    plan_pair(target, role, route, selected.get(role['id']), owns_stage, owns_stage and clear)

        for (graph, name), writes in prim_writes.items():
            consumers = sorted(writes)
            self.check_prim_input(graph, name, consumers, graph_inputs[graph])
            changes = set(writes.values())
            if len(changes) != 1:
                raise ValueError('The selected readers require different values for the shared prim path {}.'.format(name))
            before, after = changes.pop()
            payloads[graph].setdefault('prim_inputs', {})[name] = (consumers, before, after)
        return [('usd_pairs', payload) for _, payload in sorted(payloads.items())]

    @staticmethod
    def shared_usd_stage_may_clear(choices, active, selected, *, connecting):
        """Reject disputed Stage writes and return whether the Stage may be detached."""
        stage_keys = ('kind', 'file', 'proxy')
        desired = {tuple(pick[key] for key in stage_keys) for pick in selected.values() if pick is not None}
        if len(desired) > 1:
            raise ValueError('Choose all prims sharing a Stage input through the same USD file or Outliner stage.')
        protected = other_stage_users(choices, active)
        maya_camera = any(role.get('nodes', {}).get('shape') == 'camera' and role['usd']['prim_type'] == 'Camera'
                          and not selected.get(role['id']) for role, _ in active)
        if desired:
            wanted, = desired
            current = active[0][1]['stage']
            if protected and (current is None or tuple(current[key] for key in stage_keys) != wanted):
                source = '' if not current else current['file'] or current['proxy']
                reason = (' Choose a prim from {}.'.format(source) if source else ' Connect the shared Stage first.')
                raise ValueError('Another prim uses this Stage input ({}).'.format(', '.join(protected)) + reason)
            if wanted[0] != 'file' and any(role['usd'].get('file_only') for role, _ in choices):
                raise ValueError('This Stage input also serves saved-file sampling. Choose a saved USD file.')
        if connecting and maya_camera and (desired or protected):
            raise ValueError('A USD prim still uses this Stage input. Unselect that prim before switching the camera to Maya.')
        required = any(not role['usd'].get('optional') for role, _ in active)
        return not desired and not protected and (maya_camera or not connecting and required)

    def check_prim_input(self, graph, name, consumers, ports):
        port = ports.get(name)
        if (not port or port['type'] != 'string' or port['external'] or sorted(port['consumers']) != consumers
                or query_list(self.commands.listConnections(graph + '.' + name, source=False, destination=True, plugs=True))):
            raise ValueError('The prim path on {} is shared or its wiring changed. Give independently selectable '
                             'readers their own prim-path inputs in Bifrost.'.format(graph + '.' + name))

    def set_prim_input(self, graph, identity, name, consumers, before, after, journal=None):
        plug = graph + '.' + name
        if self.node_uuid(graph) != identity:
            raise ValueError('The graph containing the prim path changed: ' + plug)
        self.check_prim_input(graph, name, consumers, self.graph_ports(graph))
        current = self.commands.getAttr(plug) or ''
        if journal is None and current == after:  # A failed set may already have left its original value.
            return
        if current != before:
            raise ValueError('The prim path changed outside this operation: ' + plug)
        if journal is not None:
            journal.append(('restore_prim_input', graph, identity, name, consumers, after, before))
        self.commands.setAttr(plug, after, type='string')

    def connect_usd_pairs(self, request, journal):
        """One journaled edit per graph: every node, input, wire and value it changes comes back on failure."""
        graph, openers = request['graph'], {}
        for pair in request['pairs']:
            endpoint = pair['compound'] + '.' + pair['stage_port']
            current = self.usd_pair_route(graph, pair['compound'], {'stage': pair['stage_port'], 'prim': pair['prim_port']})
            if (current.get('stage_note') or current['stage_feed'] != pair['stage_feed']
                    or current['prim_feed'] != pair['prim_feed']):
                raise ValueError('The Stage or prim wiring changed during selection: ' + endpoint)
            time = pair.get('time')
            if time and time['kind'] == 'managed' and pair.get('time_configuration'):
                if (self.usd_time_input(graph, pair['compound'], pair['time_port']) != time
                        or time['consumers'] != [pair['compound'] + '.' + pair['time_port']]
                        or pair.get('opener') and time['configuration']['file'] != (self.opener_stage(graph, pair['opener']) or {}).get('file')):
                    raise ValueError('The USD time adapter changed or is shared; preserve its Stage binding.')
        for pair in request['pairs']:
            endpoint = pair['compound'] + '.' + pair['stage_port']
            time = pair.get('time')
            source = None
            if not pair.get('stage_locked') and pair['stage'] is not None:
                source = self.usd_opener(graph, request['graph_uuid'], pair, openers, journal) + '.stage'
                if pair['stage_feed'] != source:
                    if pair['stage_feed']:
                        self.perform(('unlink', graph, pair['stage_feed'], endpoint), journal)
                    self.perform(('link', graph, source, endpoint), journal)
            elif pair['clear_stage'] and pair['stage_feed']:
                self.perform(('unlink', graph, pair['stage_feed'], endpoint), journal)
            if time and time['kind'] == 'managed' and pair.get('time_configuration'):
                self.set_usd_time_configuration(graph, time['node'], pair['time_configuration'], journal,
                                                expected=time['configuration'])
            feed = pair['prim_feed']
            if feed['kind'] == 'literal':
                self._stock_literal(graph, pair['compound'], pair['prim_port'], pair['prim'], journal)
        for name, (consumers, before, after) in request.get('prim_inputs', {}).items():
            self.set_prim_input(graph, request['graph_uuid'], name, consumers, before, after, journal)

    def usd_opener(self, graph, identity, pair, openers, journal):
        """Share a matching opener, retarget the pair's private opener, or create one for the selected file."""
        c, stage, endpoint = self.commands, pair['stage'], pair['compound'] + '.' + pair['stage_port']
        read_only = pair.get('read_only', True)
        key = (stage['kind'], stage['file'] or stage['proxy'], read_only)
        if key in openers:
            return openers[key]

        def consumers(node):
            return root_peers(c, graph, node, 'stage')

        nodes = ['/' + name.lstrip('/') for name in query_list(c.vnnCompound(graph, '/', listNodes=True))]
        # A stock mesh reader's opener stays its own, and an opener this edit already chose keeps its stage.
        usable = []
        for node in nodes:
            if node in openers.values() or c.vnnNode(graph, node, queryTypeName=True) != STOCK_USD_NODES['stage']:
                continue
            if usd_opener_read_only(c, graph, node) != read_only:
                continue
            uses = consumers(node)
            if not uses and not (self.created_reader(graph, node) and self.standard_usd_open_settings(graph, node)):
                continue
            if not any(c.vnnNode(graph, peer.rpartition('.')[0], queryTypeName=True)
                       in (STOCK_USD_NODES['reader'], USD_ATTRIBUTE_READER) for peer in uses):
                usable.append(node)
        opener = next((node for node in usable if self.opener_stage(graph, node) == stage), None)
        if opener is None and stage['kind'] == 'file':
            opener = pair['opener']
            if (opener not in usable or consumers(opener) != [endpoint]
                    or self.string_feed(graph, opener, 'file')['kind'] != 'literal'):
                opener = self._stock_node(graph, identity, STOCK_USD_NODES['stage'], journal)
                if not read_only:
                    self._stock_literal(graph, opener, 'read_only', '0', journal)
            self._stock_literal(graph, opener, 'file', stage['file'], journal)
        elif opener is None:
            opener = self._stock_node(graph, identity, STOCK_USD_NODES['stage'], journal)
            if not read_only:
                self._stock_literal(graph, opener, 'read_only', '0', journal)
            name = self.usd_file_input(graph, stage['proxy'], journal)
            journal.append(('usd_file_unlink', graph, '.' + name, opener + '.file'))
            c.vnnConnect(graph, '.' + name, opener + '.file')
            if self.opener_stage(graph, opener) != stage:
                raise RuntimeError('Bifrost did not wire the stage file into ' + opener + '.')
        openers[key] = opener
        return opener

    def usd_file_input(self, graph, proxy, journal):
        """A string graph input the stage's filePath drives: one already there, or a new one named after the stage."""
        c, plug = self.commands, proxy + '.filePath'
        ports = self.graph_ports(graph, boundary_only=True)
        for name, state in sorted(ports.items()):
            if state['type'] == 'string' and any(source.rpartition('.')[2] == 'filePath'
                                                 and query_list(c.ls(source.rpartition('.')[0], long=True)) == [proxy]
                                                 for source in state['external']):
                return name
        base = re.sub(r'\W', '_', proxy_label(proxy)) + '_usd_file'
        name, index = base, 1
        while name in ports or c.objExists(graph + '.' + name):
            index += 1
            name = base + str(index)
        self.perform(('create_port', graph, name, 'string', self.input_group(graph, ports)), journal)
        self.perform(('connect', plug, graph + '.' + name), journal)
        return name

    def native_actions(self, graph, name, state, item, ports):
        """Import a new port as a real drag does; an existing one is rewired in place and takes its stated settings."""
        c, sources = self.commands, item['source'] if isinstance(item['source'], tuple) else (item['source'],)
        if state is None:
            paths = [plug.split('.', 1)[0] for plug in sources]
            return [('import_geometry', graph, name, [(path, self.node_uuid(path)) for path in paths],
                     item['family'], item['port_type'], item['settings'])]
        # A port made with several curves indexes them, whatever is left; a one-curve port has no element to grow.
        indexed = item['port_type'] == OBJECT_ARRAY or item.get('merged') and c.attributeQuery(name, node=graph, multi=True)
        if item.get('merged') and not indexed and len(sources) > 1:
            return [('native_regrow', graph, name, tuple(sources), item['settings'] or {})]
        actions = []
        observed = native_input_provenance(c, graph, name, state['type'])
        bindings = sorted(observed.get('bindings', ()), key=lambda binding: binding.get('element_index') or 0)
        if not (observed['state'] == 'observed' and [binding.get('source_plug') for binding in bindings] == list(sources)
                and all((binding.get('element_index') is None) != indexed for binding in bindings)):
            root = graph + '.' + name
            desired = tuple((source, root + '[{}]'.format(index) if indexed else root) for index, source in enumerate(sources))
            actions.append(('native_sources', graph, name, state['external_pairs'], desired))
        changes = native_setting_changes(c, graph, name, item['settings']) if item['settings'] else {}
        if changes:
            actions.append(('native_settings' if native_stored_settings(c, graph, name) else 'native_convert', graph, name, changes))
        return actions

    def set_array_sources(self, graph, name, before, desired, journal, check_intent=None):
        c, root = self.commands, graph + '.' + name
        if matrix_array_bindings(c, graph, name) != before:
            raise ValueError('The value array changed before application: ' + root)
        if check_intent is not None: check_intent()
        allowed = set(before) | set(desired)
        if journal is not None:
            journal.append(('restore_array_sources', graph, name, before, tuple(allowed), max(len(before), len(desired))))
        self.restore_array_sources(graph, name, desired, allowed, max(len(before), len(desired)), check_intent=check_intent)

    def set_native_sources(self, graph, name, before, desired, journal, check_intent=None):
        """Rewire the port itself. The Path box deletes and rebuilds it, which can lose consumers."""
        c, root = self.commands, graph + '.' + name
        if self.graph_ports(graph, boundary_only=True).get(name, {}).get('external_pairs') != before:
            raise ValueError('The native input changed before application: ' + root)
        if check_intent is not None: check_intent()
        settings = native_stored_settings(c, graph, name)
        if journal is not None:
            journal.append(('restore_native_sources', graph, name, before, desired, settings))
        self.replace_native_edges(graph, name, desired, before + desired, check_intent)
        if settings:
            c.bifrostGraph(graph, setInputByPathFlag=[name, 'path', native_path_value(plug for plug, _ in desired)])

    def restore_native_sources(self, graph, name, before, desired, settings):
        self.replace_native_edges(graph, name, before, before + desired)
        if settings:
            self.commands.bifrostGraph(graph, setInputByPathFlag=[name, 'path', settings.get('path') or ''])

    def set_native_settings(self, graph, name, changes, journal, check_intent=None):
        """Change only the stated fields, as the Parameter Editor does; the port and its wires stay."""
        c = self.commands
        stored = native_stored_settings(c, graph, name)
        if not stored:
            raise ValueError('This input was not made as an import, so it has no import settings: ' + name)
        for key, value in changes.items():
            if check_intent is not None: check_intent()
            if journal is not None:
                journal.append(('restore_native_setting', graph, name, key, stored.get(key, native_setting_default(key))))
            c.bifrostGraph(graph, setInputByPathFlag=[name, key, value])
        if native_setting_changes(c, graph, name, changes):
            raise RuntimeError('Bifrost did not keep the import settings on: ' + name)

    def plain_port_state(self, graph, name):
        """Everything rebuilding a port must put back: its grouping, place, wires and consumers."""
        c = self.commands
        node = next((node for node in ('/' + root.lstrip('/') for root in query_list(c.vnnCompound(graph, '/', listNodes=True)))
                     if c.vnnNode(graph, node, queryTypeName=True) == ''
                     and name in query_list(c.vnnNode(graph, node, listPorts=True, outputPort=True))), None)
        if node is None:
            raise ValueError('The input grouping of this port is unavailable: ' + name)
        group = self._native_group_snapshot(graph, node)
        return {'graph': graph, 'name': name, 'node': node, 'type': group['ports'][name]['type'],
                'position': group['outputs'].index(name), 'wires': group['ports'][name]['external_pairs'],
                'peers': group['peers'][name]}

    def rebuild_port(self, port, options=None):
        """Recreate a port in its place with its wires and consumers, with `options` or the port's own. Wires of None
        are bound by Bifrost from the path in the options, and the caller checks them."""
        c, graph, name = self.commands, port['graph'], port['name']
        options = port.get('options') if options is None else options
        identity = self.node_uuid(graph)
        if name in query_list(c.vnnCompound(graph, '/', listPorts=True)):
            with self.graph_edit(graph, identity):
                c.vnnCompound(graph, '/', deletePort=name)
        with self.graph_edit(graph, identity):
            if options is None:
                c.vnnNode(graph, port['node'], createOutputPort=[name, port['type']])
            else:
                c.vnnNode(graph, port['node'], createOutputPort=[name, port['type']], portOptions=options)
        with self.graph_edit(graph, identity):
            c.vnnCompound(graph, '/', movePort=[name, port['position']])
        for source, destination in port['wires'] or ():
            if not c.isConnected(source, destination):
                c.connectAttr(source, destination, force=False)
        for peer in port['peers']:
            with self.graph_edit(graph, identity):
                c.vnnConnect(graph, '.' + name, '/' + peer.lstrip('/'))
        rebuilt = self.plain_port_state(graph, name)
        if any(rebuilt[key] != port[key] for key in ('node', 'type', 'position', 'peers')) or (
                port['wires'] is not None and rebuilt['wires'] != port['wires']):
            raise RuntimeError('The rebuilt input did not keep its wires or place: ' + name)

    def convert_native_port(self, graph, name, changes, journal, check_intent=None):
        """Rebuild a hand-wired port as an import. Bifrost offers a plain port no other route to settings in the
        session, so this is the one deliberate rebuild of a connected port; its exact source plugs are kept."""
        port = self.plain_port_state(graph, name)
        if check_intent is not None: check_intent()
        if journal is not None:
            journal.append(('restore_plain_port', port))
        self.rebuild_port(port, native_port_options('', changes))
        self.commands.bifrostGraph(graph, setInputByPathFlag=[name, 'path', native_path_value(plug for plug, _ in port['wires'])])
        if native_setting_changes(self.commands, graph, name, changes):
            raise RuntimeError('Bifrost did not keep the import settings on: ' + name)

    def regrow_native_port(self, graph, name, sources, settings, journal, check_intent=None):
        """A one-curve import has no element for a second curve, so rebuild it with every path, as dragging several
        curves in does. Its consumers, place and import settings stay; recovery puts the one-curve port back."""
        c = self.commands
        port = self.plain_port_state(graph, name)
        stored = native_stored_settings(c, graph, name)
        kept = native_import_settings(c, graph, name) if stored else {}
        if check_intent is not None: check_intent()
        if journal is not None:
            journal.append(('restore_plain_port', dict(port, options=native_port_options('', kept) if stored else None,
                                                       path=stored.get('path') if stored else None)))
        self.rebuild_port(dict(port, wires=None), native_port_options(native_path_value(sources), dict(kept, **settings)))
        observed = native_input_provenance(c, graph, name, port['type'], ('nurbsCurve',))
        bound = [binding.get('source_plug') for binding in sorted(observed.get('bindings', ()),
                                                                  key=lambda binding: binding.get('element_index') or 0)]
        if observed['state'] != 'observed' or bound != list(sources):
            raise RuntimeError('Bifrost did not bind every curve to the rebuilt input: ' + graph + '.' + name)

    def replace_native_edges(self, graph, name, desired, allowed, check_intent=None):
        """Recover partial writes without touching foreign wires."""
        c, root = self.commands, graph + '.' + name
        known = set(plug for plug, _ in allowed)
        edges = [(c.connectionInfo(destination, sourceFromDestination=True), destination)
                 for destination in query_list(c.listConnections(root, source=True, destination=False, plugs=True,
                     connections=True, fullNodeName=True, skipConversionNodes=False))[::2]]
        if any(not any(c.isConnected(plug, destination) for plug in known) for _, destination in edges):
            raise RuntimeError('The native input gained an unexpected connection; preserve it: ' + root)
        for source, destination in edges:
            if check_intent is not None: check_intent()
            c.disconnectAttr(source, destination)
        for index in reversed(c.getAttr(root, multiIndices=True) or []):
            c.removeMultiInstance(root + '[{}]'.format(index), b=False)
        for source, destination in desired:
            if check_intent is not None: check_intent()
            c.connectAttr(source, destination, force=False)
        if any(not c.isConnected(source, destination) for source, destination in desired):
            raise RuntimeError('The requested native sources were not established: ' + root)

    def restore_array_sources(self, graph, name, desired, allowed, bound, check_intent=None):
        """Recover partial writes without touching unexpected elements or foreign wires."""
        c, root = self.commands, graph + '.' + name
        indices = c.getAttr(root, multiIndices=True)
        indices = [] if indices is None else indices
        if (not isinstance(indices, (list, tuple))
                or any(type(index) is not int or not 0 <= index < bound for index in indices)
                or len(set(indices)) != len(indices)):
            raise RuntimeError('Value array gained an unexpected element; preserve it: ' + root)
        pairs = native_source_names(c.listConnections(root, source=True, destination=False, plugs=True,
            connections=True, fullNodeName=True, skipConversionNodes=False))
        expected_destinations = {root + '[{}]'.format(index) for index in indices}
        if (len(pairs) % 2 or len(set(pairs[::2])) != len(pairs[::2])
                or not set(pairs[::2]) <= expected_destinations):
            raise RuntimeError('Value array gained an unexpected connection; preserve it: ' + root)
        resolved = []
        for destination in pairs[::2]:
            actual = c.connectionInfo(destination, sourceFromDestination=True)
            if not any(c.isConnected(source, destination) for source in allowed):
                raise RuntimeError('Value array source changed during recovery: ' + destination)
            resolved.append((actual, destination))
        for actual, destination in resolved:
            if check_intent is not None: check_intent()
            c.disconnectAttr(actual, destination)
            if c.connectionInfo(destination, sourceFromDestination=True):
                raise RuntimeError('Value-array disconnection failed: ' + destination)
        for index in reversed(indices):
            if index in (c.getAttr(root, multiIndices=True) or []):
                if check_intent is not None: check_intent()
                c.removeMultiInstance(root + '[{}]'.format(index), b=False)
        if c.getAttr(root, multiIndices=True):
            raise RuntimeError('Value-array elements were not removed: ' + root)
        for index, source in enumerate(desired):
            if check_intent is not None: check_intent()
            c.connectAttr(source, root + '[{}]'.format(index), force=False)
        actual = matrix_array_bindings(c, graph, name)
        if len(actual) != len(desired) or any(not c.isConnected(source, root + '[{}]'.format(index))
                                             for index, source in enumerate(desired)):
            raise RuntimeError('The requested ordered values were not established: ' + root)

    def array_input(self, graph, endpoint):
        node, port = endpoint.split('.', 1)
        inspected = inspect_compound_inputs(self.commands, graph, include_node_inputs=True, endpoint=(node, port))
        boundary = next((item for item in inspected['compounds'] if item['compound'] == node), None)
        item = next((item for item in boundary['inputs'] if item['port'] == port), None) if boundary else None
        if not item or not item['connections_known'] or item['mode'] in ('unknown', 'ambiguous'):
            raise ValueError('Cannot verify array input: ' + endpoint)
        return item

    @staticmethod
    def mesh_slot_layout(item):
        """Pin child order, element types and actual incoming wires, including unmapped siblings."""
        if not item or item['type'] != OBJECT_ARRAY:
            raise ValueError('The target needs an array<Object> parent input.')
        if not item['connections_known'] or item['mode'] not in ('empty', 'fanin'):
            raise ValueError('The array has a whole-input wire or its child connections cannot be verified.')
        layout = []
        for part in item['contributions']:
            wire = None
            if part['sources']:
                ref, = part['sources']
                if ref['kind'] == 'graph_input' or ref.get('input_group_port'):
                    wire = '.' + ref['port']
                elif ref['kind'] == 'root_node' and ref.get('type_name'):
                    wire = ref['node'] + '.' + ref['port']
                else:
                    raise ValueError('Cannot identify the source of ' + part['endpoint'])
            layout.append((part['endpoint'].rsplit('.', 1)[-1], part['type'], wire))
        return tuple(layout)

    def element_layout(self, graph, parent):
        """Fan-in children and build_array's variadic inputs both have an observed order."""
        if '.' in parent:
            return self.mesh_slot_layout(self.array_input(graph, parent))
        c = self.commands
        inputs = query_list(c.vnnNode(graph, parent, listPorts=True, inputPort=True))
        layout = []
        for name in inputs:
            peers = query_list(c.vnnNode(graph, parent, listConnectedNodes=True, connectedTo=name))
            if len(peers) > 1:
                raise ValueError('Cannot identify the geometry builder input ' + name)
            wire = None
            if peers:
                port = root_graph_input(c, graph, peers[0])
                if not port:
                    owner, _, name_in_group = peers[0].lstrip('/').partition('.')
                    if graph_input_group_owners(c, graph).get(name_in_group) == owner:
                        port = name_in_group
                wire = '.' + port if port else '/' + peers[0].lstrip('/')
            layout.append((name, c.vnnNode(graph, parent, queryPortDataType=name), wire))
        return tuple(layout)

    def set_geometry_elements(self, graph, identity, endpoint, mapping, role, before, paths, identities,
                              journal, check_intent=None):
        """Resolve scalar providers, then replace, append or remove only this destination's elements."""
        c = self.commands
        current = self.ordered_geometry_state(graph, self.array_input(graph, endpoint), role)
        if before.get('shared') and current.get('shared') is False:
            current['shared'] = True  # Another target in this operation may already have detached. Still copy its builder.
        if self.node_uuid(graph) != identity or current != before:
            raise ValueError('The ordered geometry input changed: ' + endpoint)
        wires = {entry['path']: entry['wire'] for entry in before['entries']
                 if entry['type'] == 'Object' and not entry['error']}
        def perform(action):
            self.perform(action, journal, check_intent=check_intent)
        original_settings = {entry['path']: entry['settings'] for entry in before['entries'] if 'settings' in entry}
        family = role['node_types'][0]
        pending = {}
        def settings_for(path):
            return dict(original_settings.get(path, {}), **role.get('settings', {}))
        ports = self.graph_ports(graph)
        wanted_maya = {path: occurrence['nodes']['object'] for path, occurrence in zip(paths, identities['occurrences'])
                       if not usd_address(path)}
        indexed_wires, native_arrays = {}, {}
        if set(wanted_maya) - wires.keys():
            for port, state in ports.items():
                if state['type'] != OBJECT_ARRAY or not state.get('array_sources'):
                    continue
                bound = native_input_provenance(c, graph, port, OBJECT_ARRAY, (family,))
                if bound['state'] != 'observed':
                    continue
                entries = sorted(bound['bindings'], key=lambda b: b['element_index'])
                if [b['element_index'] for b in entries] != list(range(len(entries))):
                    continue
                settings = native_import_settings(c, graph, port)
                if all(entry['path'] in wanted_maya and settings == settings_for(entry['path']) for entry in entries):
                    native_arrays[tuple(entry['path'] for entry in entries)] = '.' + port
                for entry in entries:
                    path = entry['path']
                    if path in wanted_maya and settings == settings_for(path):
                        indexed_wires.setdefault(path, ('.' + port, entry['element_index']))
        if indexed_wires:
            for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
                node = '/' + name.lstrip('/')
                if c.vnnNode(graph, node, queryTypeName=True) == STOCK_USD_NODES['element']:
                    ref = {'node': node, 'port': 'value', 'type_name': STOCK_USD_NODES['element']}
                    indexed = native_element_at(c, graph, ref)
                    if indexed:
                        port, entry = indexed
                        if indexed_wires.get(entry['path']) == ('.' + port, entry['element_index']):
                            wires.setdefault(entry['path'], node + '.value')
        for path, occurrence in zip(paths, identities['occurrences']):
            if check_intent is not None: check_intent()
            if path in wires or path in pending:
                continue
            usd = usd_address(path)
            if usd:
                animated = occurrence['check']['animated']
                for name in query_list(c.vnnCompound(graph, '/', listNodes=True)):
                    node = '/' + name.lstrip('/')
                    if c.vnnNode(graph, node, queryTypeName=True) != STOCK_USD_NODES['element']:
                        continue
                    try:
                        route = stock_usd_output_route(c, graph, node + '.value', True)
                    except (ValueError, RuntimeError):
                        continue  # An unrelated array extractor need not have an inspectable USD route.
                    if route and (route['file'], route['prim'], bool(route['time'])) == (*usd, animated):
                        wires[path] = node + '.value'
                        break
                else:
                    wires[path] = self.stock_usd_output({'graph': graph, 'graph_uuid': identity, 'chain': None,
                        'file': usd[0], 'prim': usd[1], 'whole_array': False, 'animated': animated}, journal)
                continue
            plug = occurrence['plugs'][plug_key(mapping)]
            settings = settings_for(path)
            name = next((name for name, state in ports.items() if state['type'] == 'Object'
                         and self.has_source(graph, name, state, plug)
                         and native_import_settings(c, graph, name) == settings), None)
            if name is None:
                pending[path] = tuple(sorted(settings.items()))
            else:
                wires[path] = '.' + name
        plain = not before['fanin'] and not before['builder']
        native_wire = native_arrays.get(tuple(paths)) if plain else None
        if (plain and not native_wire and paths and len(pending) == len(paths)
                and not indexed_wires and len(set(pending.values())) == 1):
            native_wire = self.grouped_geometry_import(graph, [wanted_maya[path] for path in paths], family,
                OBJECT_ARRAY, settings_for(paths[0]), journal, check_intent=check_intent)
        if native_wire:
            if before['wire'] != native_wire:
                if before['wire']:
                    perform(('unlink', graph, before['wire'], endpoint))
                perform(('link', graph, native_wire, endpoint))
            return
        for path in tuple(pending):
            if path in indexed_wires:
                del pending[path]
        for settings in dict.fromkeys(pending.values()):
            batch = [path for path in pending if pending[path] == settings]
            kind = 'Object' if len(batch) == 1 else OBJECT_ARRAY
            wire = self.grouped_geometry_import(graph, [wanted_maya[path] for path in batch], family, kind,
                                                dict(settings), journal, check_intent=check_intent)
            if len(batch) == 1:
                wires[batch[0]] = wire
                continue
            # The native import supplies one array. Each target position, including repeats around USD leaves,
            # gets its scalar element from that array without creating another Maya import.
            indexed_wires.update({path: (wire, index) for index, path in enumerate(batch)})
        for path, (wire, index) in indexed_wires.items():
            if path not in wires:
                if check_intent is not None: check_intent()
                getter = self._stock_node(graph, identity, STOCK_USD_NODES['element'], journal)
                self._stock_literal(graph, getter, 'index', str(index), journal)
                perform(('link', graph, wire, getter + '.array'))
                wires[path] = getter + '.value'
        fanin = before['fanin']
        parent = endpoint if fanin else before['builder']
        if not fanin and not paths:
            if before['wire']:
                perform(('unlink', graph, before['wire'], endpoint))
            return
        if not fanin and (not parent or before['shared']):
            parent = self._stock_node(graph, identity, 'BifrostGraph,Core::Array,build_array', journal)
        layout = self.element_layout(graph, parent)
        if fanin:
            # Retained occurrences keep their sockets and their own upstream wires, even when paths repeat.
            # VNN can append a child but cannot move it. Rebuild only the suffix after the common prefix.
            retained = {}
            names = {slot[0] for slot in layout}
            for entry in before['entries']:
                retained.setdefault(entry['path'], []).append(entry)
            desired = []
            for index, path in enumerate(paths, 1):
                wire = wires[path]
                if retained.get(path):
                    entry = retained[path].pop(0)
                    child = entry['destination'].rsplit('.', 1)[-1]
                    child = before.get('displaced_children', {}).get(child, child)
                    if not entry['error']:
                        wire = entry['wire']
                else:
                    child = wire[1:] if wire.startswith('.') else ''
                    number = index
                    while not child or child in names:
                        child = 'geometry_' + str(number)
                        number += 1
                    names.add(child)
                desired.append((child, 'Object', wire))
            prefix = 0
            for old, new in zip(layout, desired):
                if old[0] != new[0]:
                    break
                prefix += 1
            while len(layout) > prefix:
                perform(('mesh_slot', graph, identity, parent, layout[-1][0], layout, layout[:-1]))
                layout = layout[:-1]
            for index, slot in enumerate(desired):
                if index < prefix and layout[index] == slot:
                    continue
                after = layout[:index] + (slot,) + layout[index + 1:]
                perform(('mesh_slot', graph, identity, parent, slot[0], layout, after))
                layout = after
            return
        for index, path in enumerate(paths):
            wire = wires[path]
            if index < len(layout):
                child, _, previous = layout[index]
                if wire == previous:
                    continue
                after = layout[:index] + ((child, 'Object', wire),) + layout[index + 1:]
            else:
                number = index + 1
                names = {slot[0] for slot in layout}
                while 'geometry_' + str(number) in names:
                    number += 1
                child = 'geometry_' + str(number)
                after = layout + ((child, 'Object', wire),)
            perform(('mesh_slot', graph, identity, parent, child, layout, after))
            layout = after
        while len(layout) > len(paths):
            perform(('mesh_slot', graph, identity, parent, layout[-1][0], layout, layout[:-1]))
            layout = layout[:-1]
        if not fanin and before['wire'] != parent + '.array':
            if before['wire']:
                perform(('unlink', graph, before['wire'], endpoint))
            perform(('link', graph, parent + '.array', endpoint))

    def plan_mesh_slots(self, graph, edits, link, layouts):
        """Replace existing wires in place. Maya creates new children at the end of a variadic input."""
        for item, wire in sorted(edits, key=lambda edit: edit[0]['slot_index']):
            parent, child = item['endpoint'].rsplit('.', 1)
            key = (graph, parent)
            before = layouts.get(key, item['slot_layout'])
            names = [slot[0] for slot in before]
            if child in names:
                index = names.index(child)
                if before[index][2] == wire:
                    layouts[key] = before
                    continue
                if before[index][2] is None:
                    # Maya deletes the child when its wire is disconnected. Recreating it can lose its place or authored state.
                    raise ValueError('Connect an Object graph input to the empty slot {} before using this preset. '
                                     'Maya removes the existing slot if the new wire has to be rolled back.'.format(item['endpoint']))
                after = before[:index] + ((child, 'Object', wire),) + before[index + 1:]
            else:
                if wire is None:
                    layouts[key] = before
                    continue
                if item['slot_index'] != len(before):
                    raise ValueError('Cannot place the missing slot {} at position {} without changing the other slots. '
                                     'Match the target slot layout first.'.format(child, item['slot_index'] + 1))
                after = before + ((child, 'Object', wire),)
            link.append(('mesh_slot', graph, self.node_uuid(graph), parent, child, before, after))
            layouts[key] = after

    def set_mesh_slot(self, graph, identity, parent, child, before, after, journal=None, check_intent=None):
        c = self.commands
        if self.node_uuid(graph) != identity:
            raise ValueError('The graph containing the mesh slot was replaced.')
        node, _, port = parent.partition('.')
        address = port + '.' + child if port else child
        def layout():
            return self.element_layout(graph, parent)
        def edit(command, *args, **flags):
            with self.graph_edit(graph, identity):
                if check_intent is not None: check_intent()
                command(*args, **flags)
        current = layout()
        if current == after:
            return
        old = next((slot for slot in before if slot[0] == child), None)
        wanted = next((slot for slot in after if slot[0] == child), None)
        # A failed append may have created the child before connecting its wire.
        partial_append = old is not None and wanted is None and current == after + ((child, 'Object', None),)
        if current != before and not (journal is None and partial_append):
            raise ValueError('The array slot or its neighbors changed: ' + parent)
        if journal is not None:
            journal.append(('restore_mesh_slot', graph, identity, parent, child, after, before))
        if old is None:
            edit(c.vnnNode, graph, node, createInputPort=[address, 'Object'])
        if wanted is None:
            edit(c.vnnNode, graph, node, deletePort=address)
        elif wanted[2] is not None:
            # Replacing directly keeps the child in place. Disconnecting the VNN edge would delete it.
            edit(c.vnnConnect, graph, wanted[2], parent + '.' + child)
        if layout() != after:
            raise RuntimeError('The mesh-slot edit did not preserve the ordered connections on ' + parent)

    @staticmethod
    def array_edges(item):
        edges = []
        for occurrence in item['contributions']:
            if len(occurrence['sources']) != 1:
                raise ValueError('Every existing array contribution must have one known source.')
            ref = occurrence['sources'][0]
            if ref['kind'] == 'graph_input':
                source = '.' + ref['port']
            elif ref['kind'] == 'root_node':
                source = ref['node'] + '.' + ref['port']
            else:
                raise ValueError('An existing array contribution is unresolved.')
            edges.append((source, occurrence['endpoint']))
        return edges

    def restore_array_route(self, graph, before, desired, journal, check_intent=None):
        c, endpoint = self.commands, before['endpoint']
        current = self.array_input(graph, endpoint)
        if current != before:
            raise ValueError('The array input changed before application: ' + endpoint)
        wanted = dict(deepcopy(before), mode='direct' if desired else 'empty', contributions=[])
        if desired:
            source = ({'kind': 'graph_input', 'port': desired[1:]} if desired.startswith('.') else
                      dict(zip(('node', 'port'), desired.rsplit('.', 1)), kind='root_node'))
            wanted['contributions'] = [{'endpoint': endpoint, 'type': before['type'], 'sources': [source]}]
        child = deepcopy(wanted)
        if desired:
            child['mode'] = 'fanin'
            child['contributions'][0]['endpoint'] = (before['contributions'][0]['endpoint']
                if before['mode'] == 'fanin' else endpoint + ('.matrix_array' if before['type'] == MATRIX_ARRAY else '.value_array'))
        allowed = self.array_edges(before) + self.array_edges(wanted) + self.array_edges(child)
        if check_intent is not None: check_intent()
        if journal is not None:
            journal.append(('restore_array_route', graph, before, allowed))
        if desired and before['mode'] == 'fanin':
            wanted = child
        # An empty input exposes no established readback that distinguishes fan-in.
        # Try its ordinary route once; a rejected, unchanged empty parent may use a child.
        fallback = child if desired and before['mode'] == 'empty' else None
        self.replace_array_route(graph, wanted, allowed, before, fallback, check_intent=check_intent)

    def replace_array_route(self, graph, wanted, allowed, original=None, fallback=None, check_intent=None):
        c, endpoint = self.commands, wanted['endpoint']
        node, port = endpoint.split('.', 1)
        current = self.array_input(graph, endpoint)
        # Disconnected children can survive a failed native command. Only owned names may be removed.
        original = original or wanted
        allowed_children = {destination for _, destination in allowed if destination != endpoint}
        edges = []
        for part in current['contributions']:
            if part['endpoint'] != endpoint and part['endpoint'] not in allowed_children:
                raise RuntimeError('Array input gained an unexpected child; preserve it: ' + endpoint)
            if part['sources']:
                edges.extend(self.array_edges(dict(current, contributions=[part])))
        if any(edge not in allowed for edge in edges):
            raise RuntimeError('Array input gained an unexpected wire; preserve it: ' + endpoint)
        identity = self.node_uuid(graph)

        def edit(command, *args, **flags):
            with self.graph_edit(graph, identity):
                if check_intent is not None: check_intent()
                command(*args, **flags)

        for source, destination in reversed(edges):
            edit(c.vnnConnect, graph, source, destination, disconnect=True)
        current = self.array_input(graph, endpoint)
        for part in reversed(current['contributions']):
            if part['endpoint'] != endpoint:
                edit(c.vnnNode, graph, node, deletePort=part['endpoint'][len(node) + 1:])
        for part in wanted['contributions']:
            if part['endpoint'] != endpoint:
                edit(c.vnnNode, graph, node, createInputPort=[part['endpoint'][len(node) + 1:], part['type']])
            source, destination = self.array_edges(dict(wanted, contributions=[part]))[0]
            try:
                edit(c.vnnConnect, graph, source, destination)
            except RuntimeError:
                if fallback is None or self.array_input(graph, endpoint) != original:
                    raise
                return self.replace_array_route(graph, fallback, allowed, original, check_intent=check_intent)
        final = self.array_input(graph, endpoint)
        if (self.array_edges(final) != self.array_edges(wanted)
                or [part['type'] for part in final['contributions']] != [part['type'] for part in wanted['contributions']]):
            raise RuntimeError('Array input restoration did not reproduce its ordered routes: ' + endpoint)

    def perform(self, action, journal=None, check_intent=None):
        # Run one action. Given a journal, a forward action records the inverse that recovery will run.
        kind, *args = action
        c = self.commands

        def run(command, *values, **flags):
            if check_intent is not None: check_intent()
            if journal is not None:
                inverse = {'connect': 'disconnect', 'disconnect': 'connect', 'link': 'unlink',
                           'unlink': 'link', 'create_port': 'delete_port'}
                journal.append((inverse[kind],) + tuple(args))
            command(*values, **flags)

        if kind == 'array_sources':
            return self.set_array_sources(*args, journal=journal, check_intent=check_intent)
        elif kind == 'restore_array_sources':
            return self.restore_array_sources(*args)
        elif kind == 'import_geometry':
            graph, name, paths, family, port_type, settings = args
            return self.grouped_geometry_import(graph, paths, family, port_type, settings, journal, name, check_intent)
        elif kind == 'value_path':
            graph, name, path = args
            before = native_stored_settings(c, graph, name).get('path')
            if before != path:
                if journal is not None:
                    journal.append(('value_path', graph, name, before or ''))
                c.bifrostGraph(graph, setInputByPathFlag=[name, 'path', path])
                if native_stored_settings(c, graph, name).get('path', '') != path:
                    raise RuntimeError('The native matrix input did not retain its source paths.')
        elif kind == 'remove_input_group':
            return self.remove_input_group(args[0])
        elif kind == 'geometry_elements':
            return self.set_geometry_elements(*args, journal=journal, check_intent=check_intent)
        elif kind == 'stock_usd':
            return self.connect_stock_usd(args[0], journal)
        elif kind in ('usd_attribute_edit', 'restore_usd_attribute'):
            graph, identity, compound, port, port_type, field, before, after = args
            if self.node_uuid(graph) != identity:
                raise ValueError('The graph holding the USD reader was replaced.')
            current = self.usd_attribute_route(graph, compound, port, port_type)
            if kind == 'restore_usd_attribute' and current == after:
                return
            if current != before:
                raise ValueError('The USD reader changed outside this operation. Preserve its wiring.')
            if journal is not None and field == 'file':
                facts = self.saved_usd_inventory(after['file'], property_name=after['property'])
                self.protect_usd_edit_layers(facts['local_layers'])
            feed = before[field + '_feed']
            if journal is not None:
                journal.append(('restore_usd_attribute', graph, identity, compound, port, port_type, field, after, before))
            if feed['kind'] == 'literal':
                node, socket = (before['opener'], 'file') if field == 'file' else (before['reader'], 'prim_path')
                with self.graph_edit(graph, identity):
                    c.vnnNode(graph, node, setPortDefaultValues=[socket, after[field]])
            else:
                c.setAttr(graph + '.' + feed['name'], after[field], type='string')
            if self.usd_attribute_route(graph, compound, port, port_type) != after:
                raise RuntimeError('The USD reader did not retain its selected source.')
            return
        elif kind == 'usd_pairs':
            return self.connect_usd_pairs(args[0], journal)
        elif kind == 'usd_sampling':
            return self.apply_usd_sampling(args[0], journal)
        elif kind == 'remove_usd_time':
            return self.remove_usd_time(args[0])
        elif kind == 'restore_usd_time_literal':
            return self.restore_usd_time_literal(args[0])
        elif kind == 'usd_file_reload':
            return self.apply_usd_file_reload(args[0], journal)
        elif kind == 'restore_usd_file_reload':
            return self.restore_usd_file_reload(args[0])
        elif kind == 'render_settings':
            return self.create_render_settings(args[0], journal)
        elif kind == 'render_bootstrap':
            node = args[0]
            if c.objExists(node):
                raise ValueError('The scene initialization node name is no longer available: ' + node)
            node = c.scriptNode(name=node, scriptType=1, sourceType='python', beforeScript=RENDER_BOOTSTRAP)
            journal.append(('remove_render_node', node, self.node_uuid(node)))
            c.addAttr(node, longName=RENDER_MARKER, attributeType='long', defaultValue=1)
            c.setAttr(node + '.' + RENDER_MARKER, lock=True)
            return
        elif kind == 'remove_render_node':
            node, identity = args
            if c.objExists(node):
                if self.node_uuid(node) != identity:
                    raise ValueError('The created render-settings node was replaced: ' + node)
                c.delete(node)
            return
        elif kind == 'file_reader':
            return self.connect_file_reader(args[0], journal)
        elif kind == 'usd_file_unlink':
            graph, source, destination = args
            c.vnnConnect(graph, source, destination, disconnect=True)
            return None
        elif kind == 'string_value':
            graph, name, value = args
            plug = graph + '.' + name
            before = c.getAttr(plug) or ''
            if before != value:
                if check_intent is not None: check_intent()
                if journal is not None:
                    journal.append(('restore_string_value', plug, before))
                c.setAttr(plug, value, type='string')
            if (c.getAttr(plug) or '') != value:
                raise RuntimeError('Maya did not set {} to {}.'.format(plug, value))
            return None
        elif kind == 'restore_string_value':
            plug, value = args
            c.setAttr(plug, value, type='string')
            return None
        elif kind == 'restore_prim_input':
            return self.set_prim_input(*args)
        elif kind == 'restore_stock_literal':
            graph, node, port, value = args
            c.vnnChangeBracket(graph, open=True)
            try:
                c.vnnNode(graph, node, setPortDefaultValues=[port, value])
            finally:
                c.vnnChangeBracket(graph, close=True)
            return None
        elif kind == 'remove_stock_node':
            graph, node = args
            c.vnnChangeBracket(graph, open=True)
            try:
                c.vnnCompound(graph, '/', removeNode=node.lstrip('/'))
            finally:
                c.vnnChangeBracket(graph, close=True)
            return None
        elif kind == 'native_sources':
            return self.set_native_sources(*args, journal=journal, check_intent=check_intent)
        elif kind == 'restore_native_sources':
            return self.restore_native_sources(*args)
        elif kind == 'native_settings':
            return self.set_native_settings(*args, journal=journal, check_intent=check_intent)
        elif kind == 'restore_native_setting':
            graph, name, key, value = args
            if value is not None:  # A field this table does not know has no default to return to.
                c.bifrostGraph(graph, setInputByPathFlag=[name, key, value])
            return None
        elif kind == 'native_convert':
            return self.convert_native_port(*args, journal=journal, check_intent=check_intent)
        elif kind == 'native_regrow':
            return self.regrow_native_port(*args, journal=journal, check_intent=check_intent)
        elif kind == 'restore_plain_port':
            self.rebuild_port(args[0])
            if args[0].get('path') is not None:
                c.bifrostGraph(args[0]['graph'], setInputByPathFlag=[args[0]['name'], 'path', args[0]['path']])
            return None
        elif kind == 'array_route':
            return self.restore_array_route(*args, journal=journal, check_intent=check_intent)
        elif kind == 'restore_array_route':
            return self.replace_array_route(*args)
        elif kind in ('mesh_slot', 'restore_mesh_slot'):
            return self.set_mesh_slot(*args, journal=journal, check_intent=check_intent)
        elif kind == 'create_mesh_input':
            return self.create_mesh_input(args[0], journal)
        elif kind == 'delete_mesh_input':
            return self.delete_mesh_input(args[0])
        elif kind == 'create_curve_input':
            return self.create_curve_input(args[0], journal)
        elif kind == 'delete_curve_input':
            return self.delete_curve_input(args[0])
        elif kind in ('connect', 'disconnect'):
            connected = c.isConnected(*args)
            if kind == 'connect' and not connected:
                run(c.connectAttr, *args, force=False)
            elif kind == 'disconnect' and connected:
                run(c.disconnectAttr, *args)
            if c.isConnected(*args) != (kind == 'connect'):
                raise RuntimeError('Maya did not {} {} → {}.'.format(kind, *args))
        elif kind in ('link', 'unlink'):
            graph, source, destination = args

            def connected():
                node, port = destination.split('.', 1)
                if source.startswith('.'):
                    # The input's visible links, plus the destination node's own inputs, where fan-in children appear.
                    name = source[1:]
                    if name not in query_list(c.vnnCompound(graph, '/', listPorts=True, inputPort=True)):
                        return False
                    visible = {'/' + peer.lstrip('/') for peer in query_list(
                        c.vnnCompound(graph, '/', listNodes=True, connectedTo=name))}
                    inspection = inspect_compound_inputs(c, graph, include_node_inputs=True,
                                                         endpoint=(node, port.partition('.')[0]))
                    return destination in visible | compound_graph_consumers(inspection).get(name, set())
                return source.lstrip('/') in query_list(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=port))

            if (kind == 'link') != connected():
                if kind == 'link':
                    node, port = destination.split('.', 1)
                    if query_list(c.vnnNode(graph, node, listConnectedNodes=True, connectedTo=port)):
                        raise ValueError('The compound input changed during this operation: ' + destination)
                run(c.vnnConnect, graph, source, destination, **({'disconnect': True} if kind == 'unlink' else {}))
            if connected() != (kind == 'link'):
                raise RuntimeError('Bifrost did not {} {} → {}.'.format(kind, source, destination))
        elif kind == 'create_port':
            graph, name, data_type, group, *allocation = args
            options = {}
            if allocation:
                paths, source_group = allocation
                preferred = ('Input_by_Path' if len(paths) > 1 else paths[0].rsplit('|', 1)[-1]) if paths else None
                group = self.create_input_group(graph, preferred, journal, check_intent, None if paths else source_group)
                if paths:
                    options['portOptions'] = native_port_options('')
                args = [graph, name, data_type, group]  # The inverse owns the port on this particular new I/O node.
            if name in self.graph_ports(graph, boundary_only=True) or c.objExists(graph + '.' + name):
                raise ValueError('The new exposure name is no longer available: ' + name)
            run(c.vnnNode, graph, group, createOutputPort=[name, data_type], **options)
            if self.graph_ports(graph, boundary_only=True).get(name, {}).get('type') != data_type:
                raise RuntimeError('Bifrost did not create the expected input: ' + name)
        elif kind == 'delete_port':
            graph, name, _, _ = args
            port = self.graph_ports(graph).get(name)
            if port:
                if (port['external'] or port['consumers'] or query_list(c.listConnections(
                        graph + '.' + name, source=False, destination=True, plugs=True)) or
                        (array_element_type(port['type']) and c.getAttr(graph + '.' + name, multiIndices=True))):
                    raise RuntimeError('Cannot remove the new exposure while it still has connections: ' + name)
                c.vnnCompound(graph, '/', deletePort=name)
                if name in self.graph_ports(graph):
                    raise RuntimeError('Bifrost did not remove the new input: ' + name)

    def apply(self, preset, plan, check_intent=None):
        # Confirmation can return control to Maya. Rebuild the plan against the current graph and source identities
        # before the first edit, and require it to match the plan the artist confirmed.
        sampling = {key: plan[key] for key in ('usd_sampling', 'usd_reload') if key in plan}
        refreshed = self.plan(preset, plan['targets'], plan['sources'], plan['role'], **sampling)
        if refreshed != plan:
            raise ValueError('The planned connections changed. Refresh and try again.')
        if check_intent is not None: check_intent()
        if not plan['actions']:
            return
        c = self.commands
        def verify():
            for (graph, parent), expected in plan.get('slot_layouts', {}).items():
                if self.mesh_slot_layout(self.array_input(graph, parent)) != expected:
                    raise ValueError('The ordered mesh slot connections changed: ' + parent)
            request = plan.get('usd_time_request')
            if request:
                actual = self.usd_time_input(request['graph'], request['compound'], request['port'])
                if (actual['kind'] != 'managed' or actual['configuration'] != request['configuration']
                        or actual['consumers'] != [request['compound'] + '.' + request['port']]
                        or any(actual['controls'][name]['drivers'] or actual['controls'][name]['value'] != value
                               for name, value in request['wanted'].items())):
                    raise ValueError('The USD sampling route changed during application.')
            if plan.get('usd_reload_request'):
                self.verify_usd_reload(plan['usd_reload_request'], request)
            if plan['sources'] is not None:
                for target in planned_parts(plan['targets']):
                    graph, compound = target['key']
                    for mapping in target_mappings(preset, target):
                        if plan['role'] is not None and mapping['source'] != plan['role']:
                            continue
                        query = c.vnnCompound if preset_target_kind(preset) == 'graph' else c.vnnNode
                        actual = query(graph, compound, queryPortDataType=mapping['port'])
                        if actual != mapping['port_type']:
                            raise ValueError('{} failed to resolve to {} (reported {!r}).'.format(
                                compound + '.' + mapping['port'], mapping['port_type'], actual))
                array_roles = {role['id'] for role in preset['sources'] if (value_role(role) or usd_pick(plan['sources'].get(role['id']))
                                                                             or file_address(plan['sources'].get(role['id'])))
                               and (plan['role'] is None or plan['role'] == role['id'])}
                if array_roles:
                    actual = self._scan_target_rows(preset, plan['targets'], chosen=False)
                    for target in plan['targets']:
                        for role_id in array_roles:
                            row = actual.get(target['key'], {}).get('roles', {}).get(role_id, {})
                            expected = plan['sources'][role_id]
                            if row.get('status') != 'Connected' or row.get('source') != (list(expected) if isinstance(expected, (list, tuple)) else expected):
                                raise ValueError('The selected value sources did not verify after application.')
            usd_actions = [action[1] for action in plan['actions'] if action[0] == 'usd_pairs']
            if usd_actions:
                actual = self._scan_target_rows(preset, plan['targets'])
                for request in usd_actions:
                    for pair in request['pairs']:
                        route = self.usd_pair_route(request['graph'], pair['compound'],
                                                    {'stage': pair['stage_port'], 'prim': pair['prim_port']})
                        if (route['prim'] != pair['prim'] or pair['clear_stage'] and route['stage_feed']
                                or pair['stage'] and route['stage'] != pair['stage']):
                            raise ValueError('The USD pair of {}.{} did not verify after application.'.format(
                                pair['compound'], pair['prim_port']))
                for target in plan['targets']:
                    states = actual.get(target['key'], {}).get('roles', {})
                    for role in preset['sources']:
                        if 'usd' not in role or plan['role'] is not None and role['id'] != plan['role']:
                            continue
                        expected = (plan['sources'] or {}).get(role['id'])
                        if usd_pick(expected) and states.get(role['id'], {}).get('source') != expected:
                            raise ValueError('The selected USD prim for {} did not verify after application.'.format(role['label']))
            if self.commands is cmds and plan.get('render_bindings'):
                start_render_settings_service()

        reload_request = plan.get('usd_reload_request')
        handle = self.usd_graph_handle(reload_request['graph']) if reload_request else None
        folds = self.capture_array_folds(preset, plan)
        added = self._apply_actions(plan['actions'], verify, 'Break Connection' if plan['sources'] is None else 'Connect',
                                    check_intent=check_intent, folds=folds)
        if reload_request:
            self.remember_usd_read(reload_request, handle)
        return added

    def capture_array_folds(self, preset, plan):
        """Remember the addressed array ports independently of similarly named layout groups."""
        requested = {}
        for target in planned_parts(plan['targets']):
            graph, node = target['key']
            if node == '/':
                continue
            for mapping in preset.get('mappings', ()):
                if plan['role'] is not None and mapping['source'] != plan['role']:
                    continue
                if target.get('part') is not None and mapping.get('target') != target['part']:
                    continue
                if 'slot_index' in mapping or mapping['port_type'].startswith('array<'):
                    requested.setdefault(graph, {}).setdefault(node.lstrip('/'), set()).add(mapping['port'].partition('.')[0])
        snapshots = {}
        for graph, nodes in requested.items():
            captured = {}
            for instance in graph_layout_document(self.commands, graph).get('compoundNodes', ()):
                name = instance['nodeName']
                if name in nodes:
                    flags = port_fold_values(instance)
                    for port in nodes[name]:
                        if port in flags or port in instance.get('fanInPortNames', {}):
                            captured.setdefault(name, (instance['nodeType'], {}))[1][port] = flags.get(port)
            if captured:
                snapshots[graph] = (self.graph_lifetime(graph), captured)
        return snapshots

    def restore_array_folds(self, snapshots, check_intent=None):
        for graph, (lifetime, captured) in snapshots.items():
            if self.graph_lifetime(graph) != lifetime:
                raise ValueError('The graph changed before restoring its array display state.')
            instances = {i['nodeName']: i for i in graph_layout_document(self.commands, graph).get('compoundNodes', ())}
            changed = {}
            for name, (definition, wanted) in captured.items():
                instance = instances.get(name, {})
                if instance.get('nodeType') != definition:
                    raise ValueError('The node containing the array changed: ' + name)
                flags = port_fold_values(instance)
                if all(flags.get(port) == value for port, value in wanted.items()):
                    continue
                for port, value in wanted.items():
                    if value is None:
                        flags.pop(port, None)
                    else:
                        flags[port] = value
                # VNN replaces this entire metadata block. Merge into the current sibling states.
                fields = ';'.join(json.dumps(key, ensure_ascii=False) + '=' + json.dumps(value, ensure_ascii=False)
                                  for key, value in flags.items())
                if check_intent is not None: check_intent()
                self.commands.vnnNode(graph, '/' + name, setMetaDataFromString='PortExpandedState={' + fields + '}')
                changed[name] = flags
            if changed:
                observed = {i['nodeName']: port_fold_values(i) for i in graph_layout_document(
                    self.commands, graph).get('compoundNodes', ()) if i['nodeName'] in changed}
                if observed != changed:
                    raise RuntimeError('Bifrost did not restore the array display state on ' + graph)

    def place_created_nodes(self, journal, check_intent):
        """Place new upstream chains beside their connected inputs after all wires and ports exist."""
        batches = {}
        for entry in journal:
            if entry[0] == 'remove_stock_node':
                batches.setdefault((entry[1], '/'), []).append(entry[2])
            elif entry[0] == 'remove_input_group':
                owned = entry[1]
                batches.setdefault((owned['graph'], '/'), []).append('/' + owned['name'])
            elif entry[0] == 'remove_usd_time':
                owned = entry[1]
                graph, node = owned['graph'], owned['node']
                batches.setdefault((graph, '/'), []).append(node)
                batches[(graph, node)] = [node + '/' + name for name in
                    ['input', *(name for name, _ in owned['children']), 'output']]
        c = self.commands
        documents = {}
        font_metrics = None
        if batches and isinstance(QtWidgets.QApplication.instance(), QtWidgets.QApplication):
            font = QtGui.QFont(QtWidgets.QApplication.font())
            if sys.platform == 'darwin':
                font.setFamily('Lucida Grande')  # Bifrost's node title font on the Mac.
            font.setPixelSize(16)
            font_metrics = QtGui.QFontMetricsF(font)
        for (graph, parent), added in batches.items():
            if graph not in documents:
                documents[graph] = graph_layout_document(c, graph)
            body = documents[graph]
            if parent != '/':
                body = next((item for item in body.get('compounds', ()) if item['name'] == parent[1:]), {})
            prefix = parent.rstrip('/') + '/'
            instances = {item['nodeName']: item for item in body.get('compoundNodes', ())}
            local_types = {item['name'] for item in body.get('compounds', ())}
            sizes, pins, positions, ingress, egress = {}, {}, {}, {}, {}
            for name in query_list(c.vnnCompound(graph, parent, listNodes=True)):
                path = prefix + name
                incoming = query_list(c.vnnNode(graph, path, listPorts=True, inputPort=True))
                outgoing = query_list(c.vnnNode(graph, path, listPorts=True, outputPort=True))
                if name not in instances and not c.vnnNode(graph, path, queryTypeName=True):
                    ingress.update(dict.fromkeys(outgoing, name))
                    egress.update(dict.fromkeys(incoming, name))
                xy = query_list(c.vnnNode(graph, path, queryMetaData='LayoutPos'))
                positions[name] = tuple(map(float, xy[0].split())) if xy else (0, 0)
                if len(positions[name]) != 2 or not all(math.isfinite(v) for v in positions[name]):
                    raise ValueError('Cannot verify the graph position of ' + path)
                instance = instances.get(name, {})
                title = name
                if instance.get('nodeType') == 'USD::Stage::open_usd_stage':
                    filename = c.vnnNode(graph, path, queryPortDefaultValues='file') or ''
                    # The editor elides the middle of long paths in the stage title.
                    title = 'Open Stage "' + (filename if len(filename) <= 40 else filename[:13] + '…' + filename[-26:]) + '"'
                width = query_list(c.vnnNode(graph, path, queryMetaData='NodeWidthOffset'))
                layout = query_list(c.vnnNode(graph, path, queryMetaData='UILayout'))
                height, pins[name] = graph_layout_ports(incoming, outgoing, instance, layout[0] if layout else '{}',
                                                         instance.get('nodeType') in local_types)
                text_width = font_metrics.horizontalAdvance(title) if font_metrics is not None else 9.5 * len(title)
                if instance.get('nodeType') == 'USD::Stage::open_usd_stage':
                    text_width = max(text_width, 9.2 * len(title))
                sizes[name] = (math.ceil(225 + (float(width[0]) if width else 0)), height, math.ceil(36 + text_width))
            edges = []
            for wire in body.get('connections', ()):
                source, _, output = wire['source'].partition('.')
                target, _, port = wire['target'].partition('.')
                source = source or ingress.get(output, 'input')
                target = target or egress.get(port, 'output')
                if source in sizes and target in sizes:
                    edges.append((source, output, target, port))
            new = [path[len(prefix):] for path in added]
            saved_io = next((m for m in body.get('metadata', ()) if m['metaName'] == 'io_nodes'), {})
            inodes = next((m for m in saved_io.get('metadata', ()) if m['metaName'] == 'io_inodes'), {})
            groups = set(ingress.values()) | {m['metaName'] for m in inodes.get('metadata', ())}
            for name, (x, y) in graph_input_positions(new, edges, sizes, pins, positions, groups).items():
                path = prefix + name
                if check_intent is not None: check_intent()
                c.vnnNode(graph, path, setMetaData=['LayoutPos', '{} {}'.format(x, y)])
                written = query_list(c.vnnNode(graph, path, queryMetaData='LayoutPos'))
                if not written or tuple(map(float, written[0].split())) != (x, y):
                    raise RuntimeError('Bifrost did not retain the new position of ' + path)

        return {graph: nodes for (graph, parent), nodes in batches.items() if parent == '/'}

    def _apply_actions(self, actions, verify, label, guard=None, check_intent=None, folds=None):
        """One journal, recovery and undo-chunk boundary for every scene edit. An optional guard rechecks identities
        before each action and each recovery step."""
        c, journal = self.commands, []
        if not c.undoInfo(query=True, state=True):
            raise ValueError('Enable Maya Undo before changing connections.')
        c.undoInfo(openChunk=True, chunkName='Bifrost Graph Connector: ' + label)
        try:
            for action in actions:
                if guard is not None: guard(action)
                if check_intent is not None: check_intent()
                self.perform(action, journal, check_intent=check_intent)
            if folds:
                self.restore_array_folds(folds, check_intent)
            added = self.place_created_nodes(journal, check_intent)
            verify()
            if check_intent is not None: check_intent()
            return added
        except Exception as error:
            # Recovery cannot depend on which type a host or planning failure happens to raise.
            failures = []
            for undo in reversed(journal):
                try:
                    if guard is not None: guard(undo, recovery=True)
                    self.perform(undo)
                except Exception as recovery:
                    failures.append(str(recovery))
            if folds and journal:
                try:
                    self.restore_array_folds(folds)
                except Exception as recovery:
                    failures.append(str(recovery))
            raise RuntimeError('Connection change failed: {}. {}'.format(error,
                'Recovery incomplete: ' + '; '.join(failures) if failures else 'Previous wiring restored.')) from error
        finally:
            c.undoInfo(closeChunk=True)

# =====================================================================================================================
# Shared UI: labels, the change box's wording, dialogs, the source selector and the widgets both tabs use.
# =====================================================================================================================

def dialog_exec(dialog):
    return dialog.exec() if hasattr(dialog, 'exec') else dialog.exec_()


def recorded_target_label(target, missing='Not recorded — drop graph, then Save Preset'):
    if target['kind'] == 'graph':
        return 'Graph Inputs'
    return target.get('label') or target.get('id') or (target.get('type_name') or '').rsplit(',', 1)[-1] or missing


def compound_label(preset, missing='Not recorded — drop graph, then Save Preset'):
    return recorded_target_label(preset['target'], missing)


def saved_target_labels(preset):
    """Older presets can also contain value-node targets. Keep their mappings intact when displaying the list."""
    if 'targets' in preset:
        return [recorded_target_label(entry) for entry in preset['targets'] if not value_node_type(entry.get('type_name'))]
    return [] if value_node_type(preset['target'].get('type_name')) else [compound_label(preset)]


def target_label(compound):
    return 'Graph Inputs' if compound == '/' else compound.lstrip('/')


def instance_labels(preset, compound):
    if not isinstance(compound, tuple):
        return [(None, compound, target_label(compound))]
    types = [entry['type_name'] for entry in preset['targets']]
    return [(entry['id'], instance, target_label(instance) +
             (' as ' + recorded_target_label(entry) if types.count(entry['type_name']) > 1 else ''))
            for instance, entry in zip(compound, preset['targets'])]


def instances_label(preset, compound):
    return ', '.join(label for _, _, label in instance_labels(preset, compound))


def empty_override_label(stage_connected):
    return 'No override · Uses Stage default' if stage_connected else 'No override · Stage default when connected'


def role_destination_groups(preset, compound, role):
    """Yield each receiving instance, its table caption, and this role's full port paths."""
    ports = {}
    for mapping in preset['mappings']:
        if mapping['source'] == role['id']:
            ports.setdefault(mapping.get('target'), []).append(mapping['port'])
    pair = role.get('usd')
    if pair:
        ports.setdefault(pair.get('target'), []).extend(pair[key] for key in ('stage', 'prim', 'time') if key in pair)
    for key, instance, label in instance_labels(preset, compound):
        names = list(dict.fromkeys(ports.get(key, ())))
        if names:
            endpoint = instance + ('.' if instance != '/' else '')
            if len(names) == 1 and instance != '/':
                label = label.replace(target_label(instance), target_label(instance) + '.' + names[0], 1)
            yield target_label(instance), label, [endpoint + port for port in names]


def role_destinations(preset, compound, role):
    groups = list(role_destination_groups(preset, compound, role))
    return ', '.join(label for _, label, _ in groups), '\n'.join(path for _, _, ports in groups for path in ports)


def instances_path(compound):
    return ', '.join(compound) if isinstance(compound, tuple) else compound


def change_paths(actions, graph, sources=None):
    """The change box's lines, one path each, in the order data flows: a Maya object's attribute into
    a graph input, then that graph input into the compound or node inputs it feeds. A graph input made for this change
    says (new), and a link that replaced another says (relinked)."""
    objects = [path for choice in (sources or {}).values() for path in (choice if isinstance(choice, list) else [choice])
               if isinstance(path, str) and path.startswith('|')]

    def origin_of(plug):
        node = plug.split('.', 1)[0]
        return next((scene_label(path) for path in objects if node == path or node.startswith(path + '|')),
                    node.rsplit('|', 1)[-1])

    created = {action[2] for action in actions if action[0] in ('create_port', 'import_geometry')}
    replaced = {action[3] for action in actions if action[0] == 'unlink'}
    inputs, others = {}, []
    for action in actions:
        if action[0] in ('create_port', 'import_geometry'):
            inputs.setdefault(action[2], {'feeds': [], 'links': []})
        elif action[0] == 'connect':
            name = action[2].split('.', 1)[-1]
            inputs.setdefault(name, {'feeds': [], 'links': []})['feeds'].append(
                origin_of(action[1]) + '.' + action[1].split('.', 1)[-1])
        elif action[0] == 'link':
            origin, origin_port = action[2].split('.', 1)
            node, port = action[3].split('.', 1)
            destination = (node.lstrip('/') or graph_label(graph)) + '.' + port + (' (relinked)' if action[3] in replaced else '')
            if origin.strip('/'):  # From a node inside the graph, such as an output it already has.
                others.append('{}.{} → {}'.format(origin.lstrip('/'), origin_port, destination))
            else:
                inputs.setdefault(origin_port, {'feeds': [], 'links': []})['links'].append(destination)
        elif action[0] == 'usd_attribute_edit':
            _, _, _, compound, port, _, field, _, after = action
            others.append('{}.{}, USD {} → {}'.format(compound, port, field, after[field] or '(cleared)'))
    lines = []
    for name, item in inputs.items():
        new = ' (new)' if name in created else ''
        for feed in item['feeds']:
            lines.append('{} → graph input {}{}'.format(feed, name, new))
        if item['links']:
            lines.append('graph input {}{} → {}'.format(name, '' if item['feeds'] else new, ', '.join(item['links'])))
        elif not item['feeds']:
            lines.append('graph input {}{}'.format(name, new))
    return lines + others


@contextmanager
def busy_cursor():
    """Balance Qt's cursor stack, including nested work and failed operations."""
    QtWidgets.QApplication.setOverrideCursor(QtCore.Qt.WaitCursor)
    try:
        yield
    finally:
        QtWidgets.QApplication.restoreOverrideCursor()


def adjusted_font(widget, point_delta, font=None):
    font = widget.font() if font is None else font
    points = font.pointSizeF()
    if points <= 0:
        points = font.pixelSize() * 72.0 / widget.logicalDpiY()
    font.setPointSizeF(max(1.0, points + point_delta))
    return font


class _SelectionDialog(QtWidgets.QDialog):
    """Keep Cancel observable while an in-flight confirmation restores its effects."""

    usd_dirtiness_changed = QtCore.Signal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self.confirming = self.cancel_requested = self.choice_closed = self.committed = False
        self.finished.connect(lambda *_args: setattr(self, 'choice_closed', True))

    def changeEvent(self, event):
        super().changeEvent(event)
        if event.type() == QtCore.QEvent.ActivationChange and self.isActiveWindow():
            if hasattr(self, 'refresh_reload'):
                self.refresh_reload()
            elif hasattr(self, 'refresh_unsaved'):
                self.refresh_unsaved()

    def watch_usd_edits(self, refresh):
        try:
            from pxr import Sdf, Tf
        except ImportError:
            return
        # USD can notify from another thread. Coalesce notices and query Maya only on the dialog thread.
        timer = QtCore.QTimer(self)
        timer.setSingleShot(True)
        timer.timeout.connect(refresh)
        self.usd_dirtiness_changed.connect(timer.start, QtCore.Qt.QueuedConnection)
        def dirtiness_changed(notice, sender):
            if isValid(self):
                self.usd_dirtiness_changed.emit()
        def private_layer_changed(notice, layer):
            # A private wrapper is already dirty before the artist authors the first opinion.
            if layer and layer.anonymous:
                dirtiness_changed(notice, layer)
        listeners = [Tf.Notice.RegisterGlobally(Sdf.Notice.LayerDirtinessChanged, dirtiness_changed),
                     Tf.Notice.RegisterGlobally(Sdf.Notice.LayersDidChangeSentPerLayer, private_layer_changed)]
        # Tf retains its callback weakly. A parent can also destroy a modal child before it finishes.
        def stop(*_, callbacks=(dirtiness_changed, private_layer_changed)):
            while listeners:
                listeners.pop().Revoke()
        self.finished.connect(stop)
        self.destroyed.connect(stop)

    def reject(self):
        if self.committed: return
        if self.confirming: self.cancel_requested = True; return
        super().reject()

    def done(self, result):
        if result == QtWidgets.QDialog.Rejected:
            if self.committed: return
            if self.confirming: self.cancel_requested = True; return
        super().done(result)

    def closeEvent(self, event):
        if self.confirming: self.cancel_requested = True; event.ignore(); return
        super().closeEvent(event)


def _selection_owner_guard(widget):
    """A disposed or closed owner cannot authorize later picker effects."""
    visible, epoch = widget.isVisible(), widget._selection_epoch
    def check():
        if not isValid(widget) or widget._selection_epoch != epoch or visible and not widget.isVisible():
            raise ValueError('The source selector owner closed during the operation.')
    return check


def connector_layout_pixels(widget):
    """Scale a reference size, measured on macOS, to logical pixels at the panel's current font."""
    widget.ensurePolished()
    # At the reference size the label 'Compound/Node Input' spans 122.5 logical pixels (245 pixels at 2×).
    ink = widget.fontMetrics().tightBoundingRect('Compound/Node Input').width()
    scale = max(1.0, ink / 122.5)
    return lambda reference: round(reference * scale)


DIALOG_FONT_DELTA = 2
DIALOG_BUTTON_VERTICAL_PADDING = 6


def picker_action_font(panel):
    return adjusted_font(panel, DIALOG_FONT_DELTA, QtWidgets.QApplication.font('QDialog'))


def main_action_height(panel):
    # A wide host font can inflate the horizontal reference scale. Keep actions proportional to picker buttons.
    px = panel.layout_pixels
    caption_height = QtGui.QFontMetrics(picker_action_font(panel), panel).height()
    picker_height = caption_height + 2 * (px(DIALOG_BUTTON_VERTICAL_PADDING) + 1)
    return max(30, caption_height + 4, min(px(30), picker_height))


def secondary_dialog(parent, title, dialog_type=None):
    dialog = (dialog_type or QtWidgets.QDialog)(parent)
    dialog.setWindowTitle(title)
    px = getattr(parent.window(), 'layout_pixels', None) if parent is not None else None
    dialog.layout_pixels = px = px or connector_layout_pixels(parent or dialog)
    dialog.setStyleSheet('QLabel, QLineEdit, QComboBox, QPushButton, QRadioButton, QCheckBox { font-size: %spt; } '
                        'QPushButton { padding: %dpx %dpx; } ' %
                        (adjusted_font(dialog, DIALOG_FONT_DELTA).pointSizeF(), px(DIALOG_BUTTON_VERTICAL_PADDING), px(12))
                        + ACCENT_BUTTON_STYLE)
    shell = QtWidgets.QVBoxLayout(dialog)
    shell.setContentsMargins(0, 0, 0, 0)
    body = QtWidgets.QWidget(dialog)
    shell.addWidget(body)
    layout = QtWidgets.QVBoxLayout(body)
    layout.setSpacing(px(16))
    layout.setContentsMargins(*[px(12)] * 4)
    dialog.content_layout = layout
    return dialog, layout


def dialog_text(layout, text, warning=False):
    label = QtWidgets.QLabel(text)
    label.setTextFormat(QtCore.Qt.PlainText)
    label.setWordWrap(True)
    if warning:
        row = QtWidgets.QHBoxLayout()
        px = layout.parentWidget().window().layout_pixels
        row.setSpacing(px(12))
        icon = QtWidgets.QLabel()
        icon.setPixmap(label.style().standardIcon(QtWidgets.QStyle.SP_MessageBoxWarning).pixmap(px(32), px(32)))
        row.addWidget(icon, 0, QtCore.Qt.AlignTop)
        row.addWidget(label, 1)
        layout.addLayout(row)
    else:
        layout.addWidget(label)
    return label


def dialog_buttons(dialog, layout, choices, default='Cancel'):
    box = QtWidgets.QDialogButtonBox()
    box.layout().setSpacing(dialog.layout_pixels(DIALOG_BUTTON_GAP))
    for index, label in enumerate(choices):
        role = (QtWidgets.QDialogButtonBox.RejectRole if label == 'Cancel'
                else QtWidgets.QDialogButtonBox.AcceptRole)
        button = box.addButton(label, role)
        button.setAutoDefault(False)
        if label == default:
            button.setDefault(True)
        if label == 'Cancel':
            button.clicked.connect(dialog.reject)
        else:
            button.clicked.connect(lambda checked=False, result=index + 1: dialog.done(result))
    layout.addWidget(box)


def fit_secondary_dialog(dialog, preferred_width, preferred_height=0):
    """Fit the content at the host font. On small work areas all controls remain reachable by scrolling."""
    layout = dialog.content_layout
    px = dialog.layout_pixels
    owner = dialog.parentWidget()
    screen = (owner.screen() if owner is not None and not dialog.isVisible() else dialog.screen()).availableGeometry()
    # Leave desktop space for the native frame and title bar before the dialog has a window handle.
    max_width = max(1, screen.width() - px(16))
    max_height = max(1, screen.height() - px(40))
    layout.activate()
    minimum = layout.minimumSize()
    width = min(max(dialog.width() if dialog.isVisible() else preferred_width, minimum.width()), max_width)
    content_width = max(width, minimum.width())
    content_height = layout.totalHeightForWidth(content_width) if layout.hasHeightForWidth() else minimum.height()
    natural_height = max(minimum.height(), content_height)
    height = max(natural_height, dialog.height() if dialog.isVisible() else preferred_height)
    body = layout.parentWidget()
    if (minimum.width() > width or natural_height > max_height) and body.parentWidget() is dialog:
        dialog.layout().removeWidget(body)
        scroll = QtWidgets.QScrollArea(dialog)
        scroll.setFrameShape(QtWidgets.QFrame.NoFrame)
        scroll.setWidgetResizable(True)
        scroll.setWidget(body)
        body.setAutoFillBackground(False)
        scroll.viewport().setAutoFillBackground(False)
        dialog.layout().addWidget(scroll)
        scroll.show()
    if body.parentWidget() is not dialog:
        body.setMinimumSize(minimum.width(), natural_height)
    dialog.resize(width, min(height, max_height))


def center_picker(dialog, parent):
    if parent is not None:
        owner = parent.window()
        screen = owner.screen().availableGeometry()
        bounds = dialog.frameGeometry()
        bounds.moveCenter(owner.frameGeometry().center())
        left = max(screen.left(), min(bounds.left(), screen.right() - bounds.width() + 1))
        top = max(screen.top(), min(bounds.top(), screen.bottom() - bounds.height() + 1))
        dialog.move(left, top)


def exec_secondary_dialog(dialog):
    px = dialog.layout_pixels
    dialog.ensurePolished()
    width = max(px(460), dialog.content_layout.sizeHint().width()) + px(100)
    fit_secondary_dialog(dialog, width)
    return dialog_exec(dialog)


def deselect_new_stage_titles(added, commands):
    """Bifrost expands selected stage captions. Release only a newly added opener in the displayed root."""
    # The active graph tab may be behind the connector or in a hidden dock. Never switch tabs to reach it.
    labels = {graph.rsplit('|', 1)[-1] for graph in added}
    matches = []
    for view in QtWidgets.QApplication.allWidgets():
        if not isinstance(view, QtWidgets.QGraphicsView) or view.metaObject().className() != 'TnodeGEContainerView':
            continue
        tabs = view.parentWidget()
        while tabs is not None and not isinstance(tabs, QtWidgets.QTabWidget):
            tabs = tabs.parentWidget()
        if tabs is None or tabs.tabText(tabs.currentIndex()) not in labels or view.scene() is None:
            continue
        page = tabs.currentWidget()
        if page is view or (page is not None and page.isAncestorOf(view) and view.isVisibleTo(page)):
            matches.append((view, tabs.tabText(tabs.currentIndex())))
    if len(matches) != 1:
        return
    (view, label), = matches
    editor = 'bifrostGraphEditorControl'
    try:
        graph = commands.vnnCompoundEditor(name=editor, query=True, dgContainer=True)
        if graph not in added or graph.rsplit('|', 1)[-1] != label:
            return
        if commands.vnnCompoundEditor(name=editor, query=True, currentCompound=True) != '/':
            return
        for node in added[graph]:
            if commands.vnnNode(graph, node, queryTypeName=True) != STOCK_USD_NODES['stage']:
                continue
            filename = commands.vnnNode(graph, node, queryPortDefaultValues='file')
            position = query_list(commands.vnnNode(graph, node, queryMetaData='LayoutPos'))
            if not filename or not position:
                continue
            x, y = map(float, position[0].split())
            caption = 'Open Stage "' + filename + '"'
            matches = [item for item in view.scene().selectedItems()
                       if abs(item.scenePos().x() - x) < .05 and abs(item.scenePos().y() - y) < .05
                       and any(isinstance(child, QtWidgets.QGraphicsSimpleTextItem) and child.text() == caption
                               and child.boundingRect().width() > 2 * item.boundingRect().width()
                               for child in item.childItems())]
            if len(matches) == 1:
                matches[0].setSelected(False)
    except (RuntimeError, ValueError):
        return  # The artist may have closed or switched the editor while the result opened.


def ask(parent, title, message, choices, warning=False, default=None, rich=False, on_open=None):
    """Enter presses the default button, Escape answers Cancel; a rich message is escaped by its caller."""
    dialog, layout = secondary_dialog(parent, title)
    label = dialog_text(layout, message, warning)
    if rich:
        label.setTextFormat(QtCore.Qt.RichText)
    dialog_buttons(dialog, layout, choices, default or ('Cancel' if 'Cancel' in choices else choices[0]))
    if on_open is not None:
        # Let the editor realize the new nodes before touching its selection, within this modal's lifetime.
        timer = QtCore.QTimer(dialog)
        timer.setSingleShot(True)
        timer.timeout.connect(on_open)
        timer.start(0)
    result = exec_secondary_dialog(dialog)
    if on_open is not None:
        timer.stop()
    dialog.deleteLater()
    return choices[result - 1] if result else 'Cancel'


SOURCE_ICON_ALIASES = {'Mesh': 'mesh', 'Camera': 'camera', 'Xform': 'transform',
                       'BasisCurves': 'nurbsCurve', 'NurbsCurves': 'nurbsCurve',
                       'NurbsPatch': 'nurbsSurface', 'Points': 'particle', 'Scope': 'transform'}
SOURCE_CONTEXT_ICONS = {'maya': 'mayaIcon.png', 'usd': 'USD_generic.png', 'stage': 'USD_stage.png'}
SOURCE_FOLDER_ICONS = ('folder-open', 'folder-closed', 'out_transform')
SOURCE_UNKNOWN_ICONS = ('out_unknown', 'out_default', 'unknown')


def maya_icon(icon_name):
    """Read one named icon from Qt resources or Maya's configured icon search paths."""
    if not icon_name or '/' in icon_name or '\\' in icon_name:
        return QtGui.QIcon(), None
    paths = [':/' + icon_name]
    for directory in os.environ.get('XBMLANGPATH', '').split(os.pathsep):
        if directory:
            directory = os.path.expanduser(os.path.expandvars(directory))
            paths.append(directory.replace('%B', icon_name) if '%B' in directory
                         else os.path.join(directory, icon_name))
    for path in paths:
        if QtCore.QFile.exists(path):
            icon = QtGui.QIcon(path)
            if not icon.pixmap(20, 20).isNull():
                return icon, path
    return QtGui.QIcon(), None


def source_type_icon(node_type='', category='object'):
    """Choose a physical type/context icon independently of the logical input role."""
    if category in SOURCE_CONTEXT_ICONS:
        icon, path = maya_icon(SOURCE_CONTEXT_ICONS[category])
        if path:
            return icon, path
    node_type = SOURCE_ICON_ALIASES.get(node_type, node_type)
    names = (['out_' + node_type] if node_type else [])
    names += list(SOURCE_FOLDER_ICONS if category != 'object' else SOURCE_UNKNOWN_ICONS)
    for name in names:
        for extension in ('svg', 'png', 'xpm'):
            icon, path = maya_icon(name + '.' + extension)
            if path:
                return icon, path
    return icon, None


# The look of Select Sources' source list.
SOURCE_TREE_STYLE = ('QTreeWidget { background: #292929; padding-left: 6px; color: #dedede; border: 1px solid #555; } '
                     'QTreeWidget::item:selected { background: #46545c; border: 0; }')
STATUS_GREEN, STATUS_YELLOW, STATUS_RED = '#89c889', '#dbc66f', '#da7777'  # Status text in both tabs' tables.
ACTION_BUTTON_SIDE_PADDING = 7
DIALOG_BUTTON_GAP = 6  # Logical pixels at the connector reference font.
FIX_BUTTON_WIDTH = 42  # A Connections row's Fix; Disconnect takes the same side padding.
TABLE_EDGE = 3  # More room inside the Connections table's left and right edges.
# The blue of Connect, Fix and the other buttons that take the next step, for the window and its dialogs alike.
ACCENT_BUTTON_STYLE = ('QPushButton[accent="true"] { background-color: #4a5b65; border-color: #536975; } '
                       'QPushButton[accent="true"]:hover { background-color: #566e7b; } '
                       'QPushButton[accent="true"]:pressed { background-color: #40515b; } '
                       'QPushButton[accent="true"]:disabled { background-color: #474c50; border-color: #4b5053; color: #777777; }')


def set_accent(button, accent):
    """Blue a button, or return it to grey; Qt restyles a changed property only after a repolish."""
    if bool(button.property('accent')) != bool(accent):
        button.setProperty('accent', bool(accent))
        button.style().unpolish(button)
        button.style().polish(button)


class BranchTree(QtWidgets.QTreeWidget):
    """A tree whose expand arrows are small painted triangles rather than the host style's large ones."""

    def drawBranches(self, painter, rect, index):
        if not self.model().hasChildren(index):
            return
        x, y = rect.right() - self.indentation() // 2, rect.center().y()
        points = ([(x - 3.5, y - 2.5), (x + 3.5, y - 2.5), (x, y + 2.5)] if self.isExpanded(index)
                  else [(x - 2.5, y - 3.5), (x - 2.5, y + 3.5), (x + 2.5, y)])
        painter.save()
        painter.setRenderHint(QtGui.QPainter.Antialiasing)
        painter.setPen(QtCore.Qt.NoPen)
        painter.setBrush(QtGui.QColor('#bcbcbc'))
        painter.drawPolygon(QtGui.QPolygonF([QtCore.QPointF(*point) for point in points]))
        painter.restore()


def dialog_heading(text, parent=None):
    """A bold heading over one of a box's lists, as Select Sources titles its own."""
    label = QtWidgets.QLabel(text, parent)
    font = label.font()
    font.setBold(True)
    label.setFont(font)
    return label


def indicator_palette(control):
    """Light text and a dark box or circle, so a check box or radio reads as in Maya under any host palette."""
    palette = control.palette()
    for role, color in ((QtGui.QPalette.WindowText, '#d0d0d0'), (QtGui.QPalette.Text, '#d0d0d0'),
                        (QtGui.QPalette.Base, '#202020')):
        palette.setColor(role, QtGui.QColor(color))
        palette.setColor(QtGui.QPalette.Disabled, role, QtGui.QColor('#383838' if role == QtGui.QPalette.Base else '#777777'))
    control.setPalette(palette)


class CameraSourceOptions(QtWidgets.QWidget):
    """Draft time choices for a camera read from a saved USD file. The dialog handles an explicit reload independently."""

    def __init__(self, parent, current_source, usd, draft):
        super().__init__(parent)
        self.current_source, self.usd, self.draft = current_source, usd, draft
        if not draft:
            draft['source'] = current_source
            if usd:
                draft['usd'] = {'mode': usd['mode'], 'value': str(usd['value'])}
        self.setObjectName('camera_source_options')
        self.setStyleSheet('QLabel:disabled, QLineEdit:disabled { color: #777777; } '
                          'QLineEdit:disabled { background: #383838; }')
        layout = QtWidgets.QVBoxLayout(self)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(8)
        self.heading = dialog_heading('Camera time', self)
        self.heading.setObjectName('camera_time_heading')
        layout.addWidget(self.heading)
        self.group = QtWidgets.QButtonGroup(self)
        self.radios = {}
        for mode, text in (('keep', 'Keep existing port value'), ('follow', 'Use Maya timeline'),
                           ('fixed', 'Hold at a fixed time')):
            button = QtWidgets.QRadioButton(text, self)
            button.setObjectName('camera_time_' + mode)
            indicator_palette(button)
            self.group.addButton(button)
            self.radios[mode] = button
            layout.addWidget(button)
            button.clicked.connect(lambda checked=False, value=mode: self.choose_mode(value))
        row = QtWidgets.QHBoxLayout()
        self.value_label = QtWidgets.QLabel(self)
        self.value_label.setObjectName('camera_time_value_label')
        self.value = QtWidgets.QLineEdit(self)
        self.value.setObjectName('camera_time_value')
        self.value.setMinimumWidth(90)
        self.value.setMaximumWidth(150)
        self.value_label.setBuddy(self.value)
        indicator_palette(self.value)
        row.addWidget(self.value_label)
        row.addWidget(self.value)
        row.addStretch()
        layout.addLayout(row)
        self.value.textChanged.connect(self.value_changed)
        self.note = QtWidgets.QLabel(self)
        self.note.setObjectName('camera_time_note')
        self.note.setWordWrap(True)
        layout.addWidget(self.note)
        self.set_source(draft['source'])

    def info(self):
        """The USD time state while a USD pick is pending; a Maya camera has no time choice here."""
        return self.usd if usd_pick(self.draft['source']) else None

    def set_source(self, source):
        if source == self.draft['source'] and getattr(self, '_rendered_source', object()) == source:
            return
        self.draft['source'] = source
        self.render()

    def choose_mode(self, mode):
        if self.draft['usd']['mode'] == mode:
            return
        self.draft['usd']['mode'] = mode
        self.render()

    def value_changed(self, value):
        if 'usd' in self.draft:
            self.draft['usd']['value'] = value

    def render(self):
        self._rendered_source = self.draft['source']
        info = self.info()
        self.setVisible(bool(info) and self.draft['source'] is not None)
        if not info:
            return
        pending = self.draft['usd']
        self.heading.setText('USD camera time')
        self.heading.setVisible(info['has_time'])
        self.group.setExclusive(False)
        for mode, button in self.radios.items():
            button.setVisible(info['has_time'] and (mode != 'keep' or info['mode'] == 'keep'))
            button.setEnabled(info['mode_enabled'])
            button.setChecked(pending['mode'] == mode)
            button.setToolTip(info['reason'])
        self.group.setExclusive(True)
        self.value_label.setText('USD time code')
        self.value.setAccessibleName(self.value_label.text())
        self.value.blockSignals(True)
        self.value.setText(pending['value'])
        self.value.blockSignals(False)
        enabled = pending['mode'] == 'fixed' and info['value_enabled']
        for widget in (self.value_label, self.value):
            widget.setVisible(info['has_time'])
            widget.setEnabled(enabled)
            widget.setToolTip(info['reason'])
        if info['reason']:
            note = info['reason']
        elif pending['mode'] == 'keep':
            note = 'The existing value in {} port of the compound {} remains in use.'.format(
                info['port'], info['target'])
        elif pending['mode'] == 'follow':
            note = 'Uses the USD camera at the Maya timeline’s time, converted to the file’s time-code rate.'
        else:
            note = 'The USD camera stays at this time as the Maya timeline moves.'
        self.note.setText(note if info['has_time'] else '')

    def changes(self):
        info = self.info()
        if not info or self.draft['usd']['mode'] == 'keep':
            return {}
        pending, changes = self.draft['usd'], {}
        if pending['mode'] != info['mode']:
            if not info['mode_enabled']:
                raise ValueError(info['reason'])
            changes['follow_timeline'] = pending['mode'] == 'follow'
        if pending['mode'] == 'fixed':
            value = ConnectionScene.usd_sample_number(pending['value'].strip())
            if value != info['value']:
                if not info['value_enabled']:
                    raise ValueError(info['reason'])
                changes['fixed_time_code'] = value
        return {'usd_sampling': changes} if changes else {}


def source_selection_dialog(selection, parent=None, title=None, object_type='Object', object_types=None,
                            on_confirm=None, confirmation_text='', guarded_confirmation=False, extra_button=None,
                            options_factory=None, extra_action=None, selection_prompt='', on_reload=None, reload_source=None,
                            focus_source=None, focus_stage=None, observe_reload=None, unsaved_note=None, outliner_note=None,
                            stage_default=None):
    """Edit a pending copy; an optional confirmation callback must succeed before closing. An extra button closes the
    selector with extra_requested set, so its caller can add sources and reopen it."""

    object_types = object_types or plural_object_label(object_type)
    dialog, layout = secondary_dialog(parent, title or 'Select {} Input{}'.format(
        object_type, 's' if selection.multiple else ''), _SelectionDialog if guarded_confirmation else None)
    px = dialog.layout_pixels
    dialog.pending, dialog.confirmed = deepcopy(selection), None
    # None omits the option. False offers it without assuming a missing or unavailable prim means default.
    dialog.stage_default_chosen = bool(stage_default and not selection.contributions)
    token = QtCore.QUuid.createUuid().toString()
    role, mime_type = QtCore.Qt.UserRole, 'application/x-bifrost-pending-selection'
    trees, source_rows, selected_rows = {}, {}, {}

    class Tree(BranchTree):
        def __init__(self, side):
            super(Tree, self).__init__(dialog)
            self.side, self.drop_line = side, None
            self.parent_click = None
            self.setHeaderHidden(True)
            self.setIndentation(px(17) if side == 'source' else 0)
            self.setRootIsDecorated(side == 'source')
            self.setExpandsOnDoubleClick(False)
            self.setUniformRowHeights(True)
            self.setEditTriggers(QtWidgets.QAbstractItemView.NoEditTriggers)
            self.setIconSize(QtCore.QSize(px(42 if side == 'source' else 46), px(22)))
            self.setSelectionMode(QtWidgets.QAbstractItemView.ExtendedSelection if selection.multiple
                                  else QtWidgets.QAbstractItemView.SingleSelection)
            self.setSelectionBehavior(QtWidgets.QAbstractItemView.SelectRows)
            self.setDragEnabled(selection.multiple)
            self.setAcceptDrops(side == 'selected')
            self.setDragDropOverwriteMode(False)
            self.setDragDropMode(QtWidgets.QAbstractItemView.NoDragDrop if not selection.multiple else
                                 QtWidgets.QAbstractItemView.DragDrop if side == 'selected' else
                                 QtWidgets.QAbstractItemView.DragOnly)
            # The custom insertion line is the only drop marker; Qt's row box is misleading.
            self.setDropIndicatorShown(False)
            self.setAlternatingRowColors(side == 'selected')
            self.setStyleSheet(SOURCE_TREE_STYLE if side == 'source' else
                               'QTreeWidget { background: #1f1f1f; alternate-background-color: #262626; '
                               'color: #dedede; border: 1px solid #555; } '
                               'QTreeWidget::item:selected { background: #46545c; border: 0; }')
            self.setItemDelegate(RowDelegate(self))

        def mimeTypes(self):
            return [mime_type]

        def mousePressEvent(self, event):
            if event.button() == QtCore.Qt.LeftButton:
                self.parent_click = None
                for tree in trees.values():
                    if tree is not self:
                        tree.clearSelection()
                if self.side == 'source':
                    # Own the whole parent row, including the painted branch area.
                    point = event.position().toPoint() if hasattr(event, 'position') else event.pos()
                    item = self.itemAt(QtCore.QPoint(self.viewport().width() // 2, point.y()))
                    if item and item.childCount():
                        QtWidgets.QAbstractItemView.mousePressEvent(self, event)
                        if self.dragEnabled() and item.flags() & QtCore.Qt.ItemIsDragEnabled:
                            self.parent_click = (QtCore.QPersistentModelIndex(self.indexFromItem(item)), point)
                        else:
                            item.setExpanded(not item.isExpanded())
                        event.accept()
                        return
            super(Tree, self).mousePressEvent(event)

        def mouseMoveEvent(self, event):
            if self.parent_click is not None:
                point = event.position().toPoint() if hasattr(event, 'position') else event.pos()
                if (point - self.parent_click[1]).manhattanLength() >= QtWidgets.QApplication.startDragDistance():
                    self.parent_click = None
            super(Tree, self).mouseMoveEvent(event)

        def mouseReleaseEvent(self, event):
            pending, self.parent_click = self.parent_click, None
            super(Tree, self).mouseReleaseEvent(event)
            if pending is not None and pending[0].isValid() and event.button() == QtCore.Qt.LeftButton:
                point = event.position().toPoint() if hasattr(event, 'position') else event.pos()
                item = self.itemFromIndex(QtCore.QModelIndex(pending[0]))
                if (self.viewport().rect().contains(point)
                        and self.itemAt(QtCore.QPoint(self.viewport().width() // 2, point.y())) is item
                        and (point - pending[1]).manhattanLength() < QtWidgets.QApplication.startDragDistance()):
                    item.setExpanded(not item.isExpanded())

        def mouseDoubleClickEvent(self, event):
            if self.side == 'source' and event.button() == QtCore.Qt.LeftButton:
                # A press soon after a click arrives as a double click. Pass it on as a plain press: Qt then keeps a
                # pressed multi-selection for the drag, as it does for a slower press.
                local = event.position() if hasattr(event, 'position') else event.localPos()
                screen = event.globalPosition() if hasattr(event, 'globalPosition') else event.screenPos()
                self.mousePressEvent(QtGui.QMouseEvent(QtCore.QEvent.MouseButtonPress, local, screen, event.button(),
                                                       event.buttons(), event.modifiers()))
            else:
                super(Tree, self).mouseDoubleClickEvent(event)

        def drag_rows(self):
            def position(item):
                index, rows = self.indexFromItem(item), []
                while index.isValid():
                    rows.append(index.row())
                    index = index.parent()
                return tuple(reversed(rows))
            return sorted((item for item in self.selectedItems() if item.data(0, role) and not item.isHidden()
                           and item.flags() & QtCore.Qt.ItemIsDragEnabled),
                          key=position)

        def payload(self):
            entries = [item.data(0, role) for item in self.drag_rows()]
            # A highlighted parent covers its highlighted descendants once.
            if self.side == 'source':
                parents = {tuple(entry['key']) for entry in entries if entry['kind'] == 'parent'}
                entries = [entry for entry in entries if not any(
                    tuple(entry['key'])[:2] == key[:2] and tuple(entry['key']) != key
                    and entry['key'][2].startswith(key[2] + ('|' if key[0] == 'maya' else '/'))
                    for key in parents)]
            return {'token': token, 'revision': dialog.pending.revision, 'side': self.side, 'entries': entries}

        def drag_pixmap(self):
            rows = self.drag_rows()
            shown = rows[:4]
            width = min(380, self.viewport().width() - (28 if self.side == 'selected' else 0))
            row_height = px(50 if self.side == 'selected' else 29)
            height = len(shown) * row_height + (24 if len(rows) > 4 else 0)
            ratio = self.devicePixelRatioF()
            pixmap = QtGui.QPixmap(round(width * ratio), round(height * ratio))
            pixmap.setDevicePixelRatio(ratio)
            pixmap.fill(QtCore.Qt.transparent)
            painter = QtGui.QPainter(pixmap)
            painter.setOpacity(0.72)
            y = 0
            for item in shown:
                option = QtWidgets.QStyleOptionViewItem()
                option.initFrom(self)
                option.widget = self
                option.decorationSize = self.iconSize()
                option.rect = QtCore.QRect(0, y, width, row_height)
                option.state |= QtWidgets.QStyle.State_Selected
                self.itemDelegate().paint(painter, option, self.indexFromItem(item))
                y += row_height
            if len(rows) > 4:
                painter.fillRect(0, y, width, 24, QtGui.QColor('#46545c'))
                painter.setPen(QtGui.QColor('#ededed'))
                painter.drawText(QtCore.QRect(8, y, width - 16, 24), QtCore.Qt.AlignVCenter,
                                 '+ {} more'.format(len(rows) - 4))
            painter.end()
            return pixmap

        def startDrag(self, actions):
            # A drag, including a canceled one, must never become a parent click.
            self.parent_click = None
            payload = self.payload()
            if not payload['entries']:
                return
            mime = QtCore.QMimeData()
            mime.setData(mime_type, json.dumps(payload).encode('utf-8'))
            drag = QtGui.QDrag(self)
            drag.setMimeData(mime)
            drag.setPixmap(self.drag_pixmap())
            drag.setHotSpot(QtCore.QPoint(12, 14))
            action = QtCore.Qt.CopyAction if self.side == 'source' else QtCore.Qt.MoveAction
            execute = getattr(drag, 'exec', None) or drag.exec_
            if execute(action) in (QtCore.Qt.CopyAction, QtCore.Qt.MoveAction):
                for tree in trees.values():
                    tree.clearSelection()

        def read_drag(self, event):
            if event.source() not in trees.values() or not event.mimeData().hasFormat(mime_type):
                raise ValueError('Drag sources or selected rows from this dialog.')
            try:
                payload = json.loads(bytes(event.mimeData().data(mime_type)).decode('utf-8'))
            except (ValueError, UnicodeError):
                raise ValueError('The dragged selection is unreadable.')
            if (payload.get('token') != token or payload.get('revision') != dialog.pending.revision
                    or payload.get('side') != event.source().side):
                raise ValueError('The pending selection changed during the drag; try again.')
            return payload

        def dragEnterEvent(self, event):
            try:
                payload = self.read_drag(event)
            except ValueError:
                event.ignore()
            else:
                super(Tree, self).dragEnterEvent(event)
                event.setDropAction(QtCore.Qt.CopyAction if payload['side'] == 'source' else QtCore.Qt.MoveAction)
                event.accept()

        def dragMoveEvent(self, event):
            try:
                payload = self.read_drag(event)
            except ValueError:
                event.ignore()
            else:
                super(Tree, self).dragMoveEvent(event)
                event.setDropAction(QtCore.Qt.CopyAction if payload['side'] == 'source' else QtCore.Qt.MoveAction)
                event.accept()
                point = event.position().toPoint() if hasattr(event, 'position') else event.pos()
                item = self.itemAt(point)
                rect = self.visualItemRect(item) if item else None
                last = self.topLevelItem(self.topLevelItemCount() - 1)
                self.drop_line = ((rect.bottom() if point.y() > rect.center().y() else rect.top()) if rect else
                                  self.visualItemRect(last).bottom() if last else 1)
                self.viewport().update()

        def dragLeaveEvent(self, event):
            super(Tree, self).dragLeaveEvent(event)
            self.drop_line = None
            self.viewport().update()
            event.accept()

        def paintEvent(self, event):
            super(Tree, self).paintEvent(event)
            if self.drop_line is not None:
                painter = QtGui.QPainter(self.viewport())
                painter.setPen(QtGui.QPen(QtGui.QColor('#82b3d1'), 2))
                painter.drawLine(0, self.drop_line, self.viewport().width(), self.drop_line)
                painter.end()

        def dropEvent(self, event):
            self.drop_line = None
            try:
                payload = self.read_drag(event)
                point = event.position().toPoint() if hasattr(event, 'position') else event.pos()
                target = self.itemAt(point)
                after = bool(target and point.y() > self.visualItemRect(target).center().y())
                accepted = apply_drop(payload, target.data(0, role) if target else None, after)
            except ValueError as error:
                status.setText(str(error))
                status.show()
                event.ignore()
            else:
                if accepted:
                    event.setDropAction(QtCore.Qt.CopyAction if payload['side'] == 'source' else QtCore.Qt.MoveAction)
                    event.accept()
                else:
                    event.ignore()
            self.viewport().update()

    class RowDelegate(QtWidgets.QStyledItemDelegate):
        def initStyleOption(self, option, index):
            super(RowDelegate, self).initStyleOption(option, index)
            option.decorationSize = QtCore.QSize(px(index.data(role + 1) or 22), px(22))

        def sizeHint(self, option, index):
            size = super(RowDelegate, self).sizeHint(option, index)
            size.setHeight(max(size.height(), px(50 if self.parent().side == 'selected' else 29)))
            return size

        def paint(self, painter, option, index):
            entry = index.data(role)
            opt = QtWidgets.QStyleOptionViewItem(option)
            self.initStyleOption(opt, index)
            opt.state &= ~QtWidgets.QStyle.State_HasFocus
            if index.column() != 0 or not entry or entry['kind'] != 'object':
                super(RowDelegate, self).paint(painter, opt, index)
                return
            label, subtitle = opt.text, entry['subtitle']
            opt.text = ''
            style = opt.widget.style() if opt.widget else QtWidgets.QApplication.style()
            style.drawControl(QtWidgets.QStyle.CE_ItemViewItem, opt, painter, opt.widget)
            rect = style.subElementRect(QtWidgets.QStyle.SE_ItemViewItemText, opt, opt.widget).adjusted(3, 0, -4, 0)
            painter.save()
            painter.setClipRect(rect)
            font = QtGui.QFont(opt.font)
            painter.setFont(font)
            metrics = QtGui.QFontMetrics(font)
            painter.setPen(QtGui.QColor('#ededed'))
            title_rect = QtCore.QRect(rect.x(), rect.y() + px(4), rect.width(), px(22))
            painter.drawText(title_rect, QtCore.Qt.AlignVCenter, metrics.elidedText(label, QtCore.Qt.ElideRight, rect.width()))
            subtitle_rect = QtCore.QRect(rect.x(), rect.y() + px(26), rect.width(), px(19))
            font.setPointSizeF(max(8, adjusted_font(dialog, -1).pointSizeF()))
            painter.setFont(font)
            painter.setPen(QtGui.QColor('#a9a9a9'))
            painter.drawText(subtitle_rect, QtCore.Qt.AlignVCenter,
                             QtGui.QFontMetrics(font).elidedText(subtitle, QtCore.Qt.ElideMiddle, max(0, rect.width())))
            painter.restore()

    class Summary(QtWidgets.QLabel):
        def __init__(self):
            super(Summary, self).__init__()
            self.full_text = ''
            self.setTextFormat(QtCore.Qt.PlainText)
            self.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)

        def set_summary(self, text):
            self.full_text = text
            self.setToolTip(text)
            self.setText('\n'.join(self.fontMetrics().elidedText(line, QtCore.Qt.ElideMiddle, self.contentsRect().width())
                                   for line in text.split('\n')))

        def resizeEvent(self, event):
            super(Summary, self).resizeEvent(event)
            self.set_summary(self.full_text)

    splitter = QtWidgets.QSplitter(QtCore.Qt.Horizontal)
    layout.addWidget(splitter, 1)
    left = QtWidgets.QWidget()
    left_layout = QtWidgets.QVBoxLayout(left)
    left_layout.setContentsMargins(0, 0, 0, 0)
    left_layout.setSpacing(px(7))
    heading = dialog_heading
    left_layout.addWidget(heading('Source ' + object_types))
    search = QtWidgets.QLineEdit()
    search.setPlaceholderText('Search sources…')
    left_layout.addWidget(search)
    trees['source'] = Tree('source')
    left_layout.addWidget(trees['source'])
    splitter.addWidget(left)
    summary = Summary()
    prompt = QtWidgets.QLabel(selection_prompt, dialog)
    prompt.setObjectName('source_selection_prompt')
    prompt.setWordWrap(True)
    prompt.setTextFormat(QtCore.Qt.PlainText)
    prompt.setStyleSheet('color: ' + STATUS_YELLOW + ';')
    drag_help = 'Drag sources right to add; drag selected rows to reorder.' if selection.multiple else ''
    if selection_prompt or drag_help:
        layout.addWidget(prompt)
    if selection.multiple:
        right = QtWidgets.QWidget()
        right_layout = QtWidgets.QVBoxLayout(right)
        right_layout.setContentsMargins(0, 0, 0, 0)
        right_layout.setSpacing(px(7))
        right_layout.addWidget(heading('Selected ' + object_types))
        right_layout.addWidget(summary)
        trees['selected'] = Tree('selected')
        trees['selected'].setColumnCount(2)
        trees['selected'].header().setStretchLastSection(False)
        trees['selected'].header().setSectionResizeMode(0, QtWidgets.QHeaderView.Stretch)
        trees['selected'].header().setSectionResizeMode(1, QtWidgets.QHeaderView.Fixed)
        trees['selected'].setColumnWidth(1, px(28))
        right_layout.addWidget(trees['selected'])
        splitter.addWidget(right)
    else:
        layout.addWidget(summary)
    stage_lock = dialog_text(layout, '')
    stage_lock.setObjectName('usd_stage_lock_notice')
    stage_lock.setStyleSheet('color: ' + STATUS_YELLOW + ';')
    stage_lock.hide()
    dialog.source_options = options_factory(dialog) if options_factory else None
    if dialog.source_options is not None:
        layout.addWidget(dialog.source_options)
    if confirmation_text:
        hint = QtWidgets.QLabel(confirmation_text)
        hint.setWordWrap(True)
        layout.addWidget(hint)
    def confirmed_entries():
        return [] if dialog.stage_default_chosen else dialog.pending.confirm()

    def update_use(blocker=''):
        try:
            confirmed_entries()
        except ValueError as error:
            blocker = str(error)
        use.setEnabled(not blocker)
        use.setToolTip(blocker)

    if unsaved_note:
        edits = dialog_text(layout, '')
        edits.setObjectName('usd_unsaved_notice')
        edits.setStyleSheet('color: ' + STATUS_YELLOW + ';')
        edits.hide()
        def refresh_unsaved():
            if not isValid(dialog) or dialog.choice_closed or dialog.confirming:
                return
            for key, row in stage_rows.items():
                if (outliner_note and key.startswith('outliner:') and row.childCount()
                        and len(selection.stage_groups[selection.tree_stages[key]]) == 1):
                    stage_note = outliner_note(key[len('outliner:'):])
                    row.setText(0, selection.stages[key] + (' (unsaved changes)' if stage_note else ''))
                    row.setToolTip(0, '\n'.join(filter(None, (selection.stage_tips.get(key), stage_note))))
            note, blocker = unsaved_note([entry['source'] for entry in dialog.pending.contributions],
                                         dialog.pending.revision == selection.revision)
            update_use(blocker)
            edits.setText(note)
            edits.setVisible(bool(note))
            if dialog.reload_button is not None:
                render_reload()
        dialog.refresh_unsaved = refresh_unsaved
        dialog.watch_usd_edits(refresh_unsaved)
    status = QtWidgets.QLabel()
    status.setTextFormat(QtCore.Qt.PlainText)
    status.setWordWrap(True)
    status.setStyleSheet('color: #e3b875;')
    status.hide()
    layout.addWidget(status)
    def show_feedback(text, failed=False):
        status.setProperty('completed_reload', False)
        status.setStyleSheet('color: #e3b875;' if failed else '')
        status.setText(text)
        status.show()
    dialog.show_feedback = show_feedback
    buttons = QtWidgets.QHBoxLayout()  # Cancel, then the action on its right; a button box takes Maya's order instead.
    buttons.addStretch()
    cancel, use = QtWidgets.QPushButton('Cancel'), QtWidgets.QPushButton('Use selection')
    for button in (cancel, use):
        buttons.addWidget(button)
    use.setDefault(True)  # Enter uses the selection, as in every box over the window.
    use.setProperty('accent', True)  # Blue, as File… is.
    cancel.setAutoDefault(False)
    use.setAutoDefault(False)
    cancel.clicked.connect(dialog.reject)
    dialog.reload_button = None
    if reload_source is not None:
        reload_button = dialog.reload_button = QtWidgets.QPushButton('Reload USD')
        reload_button.setObjectName('reload_usd_file')
        reload_button.setAutoDefault(False)
        reload_button.setToolTip('Reread the connected file for every input sharing this opener. Cancel keeps the reload.')
        buttons.insertWidget(0, reload_button)
        reload_notice = QtWidgets.QLabel(dialog)
        reload_notice.setObjectName('usd_reload_notice')
        reload_notice.setTextFormat(QtCore.Qt.PlainText)
        reload_notice.setWordWrap(True)
        reload_notice.setStyleSheet('color: ' + STATUS_YELLOW + ';')
        layout.addWidget(reload_notice)
        reload_notice.hide()
        watcher = QtCore.QFileSystemWatcher(dialog)
        watched_layers = {usd_address(reload_source)[0]} if observe_reload else set()
        reload_state, held, reason = 'unknown', False, ''

        def render_reload():
            picked = [entry['source'] for entry in dialog.pending.contributions]
            applicable = picked == [reload_source] and dialog.pending.sources.get(reload_source, {}).get('available', False)
            reload_button.setVisible(not held)
            reload_button.setEnabled(bool(applicable and not held and not reason))
            set_accent(reload_button, reload_button.isEnabled() and reload_state == 'changed')
            notice = reason
            if not notice and held and reload_state == 'changed' and not (unsaved_note and edits.text()):
                notice = 'USD changed on disk while open in MayaUSD. If Bifrost looks out of date, reopen this scene.'
            reload_notice.setText(notice if picked == [reload_source] or not picked else '')
            reload_notice.setVisible(bool(reload_notice.text()))

        def refresh_reload(*event):
            nonlocal reload_state, held, reason, watched_layers
            if not observe_reload or not isValid(dialog) or dialog.choice_closed or dialog.confirming:
                return
            reason = ''
            try:
                reload_state, held, revision, reason = observe_reload()
                watched_layers = set(revision)
            except (OSError, RuntimeError, ValueError) as error:
                reload_state, reason = 'unknown', str(error)
            if not isValid(dialog) or dialog.choice_closed:
                return
            if (reason or reload_state == 'changed') and status.property('completed_reload'):
                status.hide()
            # Atomic saves can replace the watched inode. Watch its parent until a missing layer returns.
            desired = {path if os.path.isfile(path) else os.path.dirname(path) for path in watched_layers}
            watched = set(watcher.files() + watcher.directories())
            if watched - desired:
                watcher.removePaths(sorted(watched - desired))
            if desired - watched:
                watcher.addPaths(sorted(desired - watched))
            if unsaved_note:
                refresh_unsaved()
            else:
                render_reload()
            return reload_state if not held and not reason else None

        dialog.refresh_reload = refresh_reload
        watcher.fileChanged.connect(refresh_reload)
        watcher.directoryChanged.connect(refresh_reload)
    dialog.extra_requested = False
    if extra_button:
        extra = QtWidgets.QPushButton(extra_button)
        extra.setProperty('accent', True)
        extra.setAutoDefault(False)
        buttons.insertWidget(0, extra)

        def request_extra():
            if getattr(dialog, 'confirming', False):
                return
            if extra_action is not None and not extra_action(dialog):
                return
            if not isValid(dialog) or getattr(dialog, 'choice_closed', False):
                return
            dialog.extra_requested = True
            dialog.reject()

        extra.clicked.connect(request_extra)
        dialog.extra_button = extra
    layout.addLayout(buttons)
    icon_cache, dialog.icon_resources = {}, {}

    def row_icon(node_type='', category='object', draggable=True, inset=0):
        draggable = draggable and selection.multiple
        key = (node_type, category, draggable, inset)
        if key in icon_cache:
            return icon_cache[key]
        native_icon, resource = source_type_icon(node_type, category)
        dialog.icon_resources[category + ':' + node_type] = resource
        ratio = dialog.devicePixelRatioF()
        pixmap = QtGui.QPixmap(round(px((42 if draggable else 22) + inset) * ratio), round(px(22) * ratio))
        pixmap.setDevicePixelRatio(ratio)
        pixmap.fill(QtCore.Qt.transparent)
        painter = QtGui.QPainter(pixmap)
        painter.setRenderHint(QtGui.QPainter.Antialiasing)
        painter.scale(px(22) / 22.0, px(22) / 22.0)
        painter.translate(inset, 0)
        if draggable:
            painter.setPen(QtCore.Qt.NoPen)
            painter.setBrush(QtGui.QColor('#a7afb5'))
            for x in (4, 9):
                for y in (6, 11, 16):
                    painter.drawEllipse(QtCore.QPointF(x, y), 1.2, 1.2)
        painter.translate(20 if draggable else 0, 0)
        if not native_icon.isNull():
            native_icon.paint(painter, QtCore.QRect(1, 1, 20, 20))
            painter.end()
            icon_cache[key] = QtGui.QIcon(pixmap)
            return icon_cache[key]
        painter.translate(-18, 0)
        painter.setBrush(QtCore.Qt.NoBrush)
        painter.setPen(QtGui.QPen(QtGui.QColor('#c7d4dd'), 1.5))
        if category != 'object':
            path = QtGui.QPainterPath()
            path.moveTo(19, 6); path.lineTo(25, 6); path.lineTo(27, 9)
            path.lineTo(38, 9); path.lineTo(38, 18); path.lineTo(19, 18); path.closeSubpath()
            painter.drawPath(path)
        else:
            points = [QtCore.QPointF(x, y) for x, y in ((28, 2), (37, 7), (37, 16), (28, 21), (19, 16), (19, 7))]
            painter.drawPolygon(QtGui.QPolygonF(points))
            painter.drawLine(QtCore.QPointF(19, 7), QtCore.QPointF(28, 12))
            painter.drawLine(QtCore.QPointF(37, 7), QtCore.QPointF(28, 12))
            painter.drawLine(QtCore.QPointF(28, 12), QtCore.QPointF(28, 21))
        painter.end()
        icon_cache[key] = QtGui.QIcon(pixmap)
        return icon_cache[key]

    def source_branch(branch, owner):
        identity = branch['source']
        source = dialog.pending.sources.get(identity)
        item = QtWidgets.QTreeWidgetItem(owner, [source['label'] if source else branch['label']])
        entry = {'kind': 'source' if source else 'parent', 'key': branch['key'], 'source': identity}
        item.setData(0, role, entry)
        draggable = dialog.pending.source_draggable(branch['key'])
        item.setData(0, role + 1, 42 if draggable else 22)
        item.setIcon(0, row_icon(source.get('node_type', '') if source else 'transform',
                                'object' if source else 'folder', draggable))
        item.setToolTip(0, dialog.pending.path_label(branch['key']) +
                        ('\n' + source['description'] if source and source.get('description') else ''))
        if source and not source['available']:
            item.setFlags(item.flags() & ~QtCore.Qt.ItemIsSelectable & ~QtCore.Qt.ItemIsDragEnabled)
            item.setForeground(0, QtGui.QColor('#888888'))
        elif not source and not draggable:
            item.setFlags(item.flags() & ~QtCore.Qt.ItemIsSelectable & ~QtCore.Qt.ItemIsDragEnabled)
        elif not draggable:
            item.setFlags(item.flags() & ~QtCore.Qt.ItemIsDragEnabled)
        if group_hint := group_hints.get(branch['key'][:2]):
            item.setToolTip(0, item.toolTip(0) + '\n' + group_hint)
        source_rows[tuple(branch['key'])] = item
        if not source or not source['aggregate']:
            for child in branch['children']:
                source_branch(child, item)

    def context_row(owner, label, category='folder'):
        item = QtWidgets.QTreeWidgetItem(owner, [label])
        item.setFlags(QtCore.Qt.ItemIsEnabled)
        item.setIcon(0, row_icon(category=category, draggable=False))
        return item

    source_root = trees['source']
    default_row = None
    if stage_default is not None:
        default_row = QtWidgets.QTreeWidgetItem(source_root, ['Stage default'])
        default_row.setFlags(QtCore.Qt.ItemIsEnabled | QtCore.Qt.ItemIsSelectable)
        default_row.setToolTip(0, 'Leave the prim path empty so the compound can use its stage default.')
    group_hints = {}
    maya_branches = selection.source_tree('maya')  # A USD-only object lists no Maya heading.
    maya_root = (context_row(source_root, 'Maya', 'maya') if (selection.stages or selection.folders) and maya_branches
                 else source_root)
    for branch in maya_branches:
        source_branch(branch, maya_root)
    bifrost_branches = selection.source_tree('bifrost')
    if bifrost_branches:
        bifrost_root = context_row(source_root, 'Bifrost outputs')
        for branch in bifrost_branches:
            source_branch(branch, bifrost_root)
    stage_rows = {}
    if selection.stages:
        usd_root = context_row(source_root, selection.usd_heading, 'usd')
        filenames = {group: next((key[5:] for key in stages if key.startswith('file:')), '')
                     for group, stages in selection.stage_groups.items()}
        name_counts = {}
        for filename in filenames.values():
            basename = os.path.normcase(os.path.basename(filename))
            name_counts[basename] = name_counts.get(basename, 0) + 1
        for group, stages in selection.stage_groups.items():
            label, tip = selection.stages[group], selection.stage_tips.get(group, group)
            filename = filenames[group]
            if len(stages) > 1:
                label = os.path.basename(filename or tip)
                tip = '\n'.join(dict.fromkeys(key.partition(':')[2] for key in stages))
                group_hints['usd', group] = tip
            if filename and name_counts.get(os.path.normcase(label), 0) > 1:
                label = filename
            stage_root = context_row(usd_root, label, 'stage')
            stage_root.setToolTip(0, tip)
            for stage in stages:
                stage_rows[stage] = stage_root
            for branch in selection.source_tree('usd', group):
                source_branch(branch, stage_root)
    if selection.folders:
        files_root = context_row(source_root, 'Files')
        for folder, label in selection.folders.items():
            folder_root = context_row(files_root, label)
            folder_root.setToolTip(0, label)
            for branch in selection.source_tree('file', folder):
                source_branch(branch, folder_root)
    source_root.expandToDepth(3)

    def refresh(focus=()):
        status.clear()
        status.hide()
        items = dialog.pending.contributions
        notices = [selection.sources[item['source']].get('lock_notice') for item in items]
        if (focus_stage and not dialog.stage_default_chosen and dialog.pending.revision == selection.revision):
            notices.extend(source.get('lock_notice') for source in selection.sources.values()
                           if source['stage'] == focus_stage)
        stage_lock.setText('\n'.join(dict.fromkeys(filter(None, notices))))
        stage_lock.setVisible(bool(stage_lock.text()))
        show_prompt = (dialog.pending.revision == selection.revision if selection.multiple
                       else not (items or dialog.stage_default_chosen))
        prompt.setText(selection_prompt if selection_prompt and show_prompt else drag_help)
        prompt.setVisible(bool(prompt.text()))
        if unsaved_note:
            refresh_unsaved()
        elif dialog.reload_button is not None:
            render_reload()
        if selection.multiple:
            tree = trees['selected']
            tree.clear()
            selected_rows.clear()
            for entry in dialog.pending.ordered_items():
                source = dialog.pending.sources[entry['source']]
                text = '{}.  {}'.format(entry['ordinal'], source['label'])
                row = QtWidgets.QTreeWidgetItem(tree, [text, '×'])
                subtitle = dialog.pending.source_path_label(entry['source']) + ('' if source['available'] else ' — unavailable')
                row.setData(0, role, {'kind': 'object', 'id': entry['id'], 'source': entry['source'], 'subtitle': subtitle})
                row.setData(0, role + 1, 46)
                row.setIcon(0, row_icon(source.get('node_type', ''), inset=4))
                row.setToolTip(0, subtitle)
                row.setToolTip(1, 'Remove this occurrence from the selection')
                row.setTextAlignment(1, QtCore.Qt.AlignCenter)
                selected_rows[entry['id']] = row
            if focus:
                row = selected_rows[focus[0]]
                tree.setCurrentItem(row, 0, QtCore.QItemSelectionModel.NoUpdate)
                tree.scrollToItem(row)
            update_ordered_summary()
        else:
            breadcrumb = 'Stage default' if dialog.stage_default_chosen else 'None'
            if items:
                source = dialog.pending.sources[items[0]['source']]
                group = selection.tree_stages.get(source['stage'])
                if group is not None and len(selection.stage_groups[group]) > 1:
                    breadcrumb = ' > '.join([selection.usd_heading, stage_rows[group].text(0)] + source['path'][1:].split('/'))
                else:
                    breadcrumb = dialog.pending.source_path_label(items[0]['source'])
            note = selection.usd_file_note(items[0]['source']) if items else ''
            summary.set_summary('\n'.join(filter(None, ('Selected: ' + breadcrumb, note))))
        if dialog.source_options is not None:
            dialog.source_options.set_source(items[0]['source'] if items else None)
        if not unsaved_note:
            update_use()

    def repeat_or_reorder(identities, entries):
        from html import escape
        subject = escape(dialog.pending.sources[identities[0]]['label']) if len(identities) == 1 else 'Objects'
        parents = [dialog.pending.path_label(tuple(entry['key'])) for entry in entries if entry['kind'] == 'parent'
                   and any(source in identities for source in dialog.pending.members_under(tuple(entry['key'])))]
        location = ' in ' + escape(', '.join(parents)) if parents else ''
        message = '{}{} {} already in the <b>Selected</b> column.<br>Do you want to repeat or reinsert and reorder {}?'.format(
            subject, location, 'is' if len(identities) == 1 else 'are', subject if len(identities) == 1 else 'those objects')
        box, box_layout = secondary_dialog(dialog, 'Repeat or Reinsert Objects')
        label = dialog_text(box_layout, message, warning=True)
        label.setTextFormat(QtCore.Qt.RichText)
        choices = ['Repeat', 'Reorder', 'Cancel']
        dialog_buttons(box, box_layout, choices)
        result = exec_secondary_dialog(box)
        box.deleteLater()
        return choices[result - 1] if result else 'Cancel'

    def apply_drop(payload, target=None, after=False):
        if payload.get('token') != token or payload.get('revision') != dialog.pending.revision:
            raise ValueError('The pending selection changed during the drag; try again.')
        entries = payload['entries']
        if not entries:
            return False
        candidate, original_revision = dialog.pending.edit_copy(), dialog.pending.revision
        order = [item['id'] for item in candidate.contributions]
        before = None
        if target:
            position = order.index(target['id']) + int(after)
            before = order[position] if position < len(order) else None
        if payload['side'] == 'source':
            identities = []
            for entry in entries:
                if not candidate.source_draggable(entry['key']):
                    raise ValueError('This Source row is for navigation; drag an eligible object or folder.')
                if entry['kind'] == 'parent':
                    identities.extend(candidate.members_under(tuple(entry['key'])))
                else:
                    identities.append(entry['source'])
            identities = list(dict.fromkeys(identities))
            if not identities:
                raise ValueError('This selection has no available compatible sources.')
            overlaps = candidate.overlapping_sources(identities)
            action = 'add'
            if overlaps:
                choice = repeat_or_reorder(overlaps, entries)
                if choice == 'Cancel':
                    return False
                if dialog.pending.revision != original_revision:
                    raise ValueError('The pending selection changed; drag the sources again.')
                action = choice.lower()
            focus = candidate.add_sources(identities, before, action)
        elif all(entry['kind'] == 'object' for entry in entries):
            focus = [entry['id'] for entry in entries]
            candidate.move_objects(focus, before)
        else:
            raise ValueError('Drag sources or selected object rows.')
        dialog.pending = candidate
        refresh(focus)
        return True

    def remove_item(item, column):
        if column != 1:
            return
        entry = item.data(0, role)
        dialog.pending.remove_object(entry['id'])
        refresh()

    def filter_sources(text):
        text = text.casefold()
        def visit(item):
            child_matches = [visit(item.child(index)) for index in range(item.childCount())]
            match = text in item.text(0).casefold() or text in item.toolTip(0).casefold()
            visible = item is default_row or match or any(child_matches)
            item.setHidden(not visible)
            if text and any(child_matches):
                item.setExpanded(True)
            return visible
        for index in range(source_root.topLevelItemCount()):
            visit(source_root.topLevelItem(index))

    def choose_single():
        rows = source_root.selectedItems()
        if rows:
            entry = rows[0].data(0, role)
            if rows[0] is default_row:
                for item in dialog.pending.contributions:
                    dialog.pending.remove_object(item['id'])
                dialog.stage_default_chosen = True
                refresh()
            elif entry and entry['kind'] == 'source':
                dialog.stage_default_chosen = False
                dialog.pending.add_sources([entry['source']])
                refresh()

    def update_ordered_summary():
        count = len(dialog.pending.contributions)
        text = '{} input{}'.format(count, '' if count == 1 else 's')
        rows = trees['selected'].selectedItems() or source_root.selectedItems()
        if len(rows) == 1:
            entry = rows[0].data(0, role)
            if entry and entry.get('source'):
                note = selection.usd_file_note(entry['source'])
                if note:
                    text += '\n' + note
        summary.set_summary(text)

    def check_confirmation():
        if (not isValid(dialog) or not dialog.confirming or dialog.choice_closed or dialog.cancel_requested
                or confirmed_entries() != dialog.confirmation_selection
                or dialog.source_options is not None and dialog.source_options.draft != dialog.confirmation_options):
            raise ValueError('The source selection was closed, cancelled or changed during confirmation.')

    selection_failure = 'This selection could not be applied. Select proper source or Cancel.'

    def guarded_action(callback, close_on_success):
        if not isValid(dialog) or dialog.choice_closed or dialog.confirming: return
        dialog.confirming = True
        feedback, failed = None, False
        try:
            confirmed = deepcopy(confirmed_entries()); dialog.confirmation_selection = confirmed
            dialog.confirmation_options = deepcopy(dialog.source_options.draft) if dialog.source_options is not None else None
            check_confirmation(); use.setEnabled(False)
            result = callback(confirmed) if callback is not None else True
            if isinstance(result, str):
                feedback = result
            if not result:
                raise ValueError(selection_failure)
            # The callback's operation guards own cancellation until commit.
            # A late Cancel cannot relabel an already applied transaction.
            if close_on_success:
                dialog.committed = True; dialog.confirmed = confirmed
                if isValid(dialog): dialog.accept()
        except _SharedUsdReload as error:
            if callback is not on_reload:
                feedback, failed = str(error), True
            # The next observation renders the held state, including any known saved change.
        except (RuntimeError, ValueError, OSError) as error:
            feedback, failed = str(error), True
        finally:
            dialog.confirming = False
            if isValid(dialog) and not dialog.choice_closed:
                if dialog.cancel_requested and not dialog.committed: dialog.reject()
                else:
                    if dialog.reload_button is not None and callback is on_reload:
                        dialog.refresh_reload()
                    refresh()
                    if feedback and not (unsaved_note and edits.text() == feedback):
                        show_feedback(feedback, failed)
                        status.setProperty('completed_reload', callback is on_reload and not failed)

    def accept():
        try:
            confirmed = confirmed_entries()
            if on_confirm is not None and not on_confirm(confirmed):
                raise ValueError(selection_failure)
        except (RuntimeError, ValueError) as error:
            status.setText(str(error)); status.show()
            return
        dialog.confirmed = confirmed
        dialog.accept()

    # Opt in only when the callback guards every forward effect until commit.
    if guarded_confirmation: dialog.check_confirmation = check_confirmation
    search.textChanged.connect(filter_sources)
    def clear_other_highlights(active):
        if active.selectedItems():
            for tree in trees.values():
                if tree is not active:
                    tree.clearSelection()

    for tree in trees.values():
        tree.itemSelectionChanged.connect(lambda active=tree: clear_other_highlights(active))
    if selection.multiple:
        for tree in trees.values():
            tree.itemSelectionChanged.connect(update_ordered_summary)
        trees['selected'].itemClicked.connect(remove_item)
    else:
        if dialog.stage_default_chosen:
            source_root.setCurrentItem(default_row)
        if selection.contributions:
            existing = selection.contributions[0]['source']
            if focus_stage is None or selection.tree_key(existing)[1] == selection.tree_stages.get(focus_stage):
                focus_source = existing
    focus_row = stage_rows.get(focus_stage)
    if focus_source in selection.sources:
        focus_row = source_rows.get(selection.tree_key(focus_source))
        if focus_row is not None:
            source_root.setCurrentItem(focus_row)
    if focus_row is not None:
        ancestor = focus_row
        while ancestor is not None:
            ancestor.setExpanded(True)
            ancestor = ancestor.parent()
        # Qt scrolls only a visible view. Focusing the Sources pane does not add an ordered occurrence.
        QtCore.QTimer.singleShot(0, lambda: isValid(source_root) and source_root.scrollToItem(
            focus_row, QtWidgets.QAbstractItemView.PositionAtCenter))
    if not selection.multiple:
        # Restoring the highlight must preserve an existing stage-following contribution.
        source_root.itemSelectionChanged.connect(choose_single)
        if focus_source and not selection.contributions:
            choose_single()
    if guarded_confirmation:
        use.clicked.connect(lambda: guarded_action(on_confirm, True))
        if dialog.reload_button is not None:
            dialog.reload_button.clicked.connect(lambda: guarded_action(on_reload, False))
    else:
        use.clicked.connect(accept)
    dialog.trees, dialog.search, dialog.use_button = trees, search, use
    dialog.apply_drop = apply_drop
    refresh()
    if dialog.source_options is not None:
        source_root.setMinimumHeight(px(160))
    fit_secondary_dialog(dialog, px(880 if selection.multiple else 570), px(680 if dialog.source_options is not None else 540))
    splitter.setSizes([390, 470])
    center_picker(dialog, parent)
    return dialog


def preset_name_dialog(parent, title, label, text=''):
    dialog, layout = secondary_dialog(parent, title)
    field = QtWidgets.QVBoxLayout()
    field.setSpacing(dialog.layout_pixels(6))
    dialog_text(field, label)
    entry = QtWidgets.QLineEdit(text)
    field.addWidget(entry)
    layout.addLayout(field)
    dialog_buttons(dialog, layout, ['OK', 'Cancel'], default='OK')
    entry.setFocus()
    entry.selectAll()
    accepted = exec_secondary_dialog(dialog) == QtWidgets.QDialog.Accepted
    name = entry.text().rstrip(' ')
    dialog.deleteLater()
    return name, accepted


def confirm_mapping_replacement(parent, model):
    dialog, layout = secondary_dialog(parent, 'Replace Preset Mapping')
    dialog_text(layout, 'You are about to replace the mapping in the preset {}.'.format(model.draft['name'] or 'Unnamed preset'),
                warning=True)
    for text in (
            'The current mapping will be replaced in the editor.',
            'Click Save Preset afterward to write the replacement to disk.\nScene connections are unchanged.'):
        dialog_text(layout, text)
    dialog_buttons(dialog, layout, ['Replace Mapping', 'Cancel'])
    accepted = exec_secondary_dialog(dialog) == QtWidgets.QDialog.Accepted
    dialog.deleteLater()
    return accepted


class GraphDrop(QtWidgets.QLabel):
    graph_dropped = QtCore.Signal(str)

    def __init__(self, parent=None):
        super(GraphDrop, self).__init__(parent)
        self.setAcceptDrops(True)
        self.setMinimumHeight(38)
        self.setAlignment(QtCore.Qt.AlignCenter)
        self.setStyleSheet('background-color: #252525; color: #ededed; border: 1px solid #171717; padding: 6px;')

    def sizeHint(self):
        size = super(GraphDrop, self).sizeHint()
        # Keep the compact reference height, with room above and below a larger Maya font.
        size.setHeight(max(size.height(), self.minimumHeight(), 2 * self.fontMetrics().lineSpacing() + 6))
        return size

    def dragEnterEvent(self, event):
        if event.mimeData().hasText():
            event.acceptProposedAction()
        else:
            event.ignore()

    def dropEvent(self, event):
        if event.mimeData().hasText():
            event.acceptProposedAction()
            self.graph_dropped.emit(event.mimeData().text().strip())

    @contextmanager
    def reading(self):
        previous = self.text()
        with busy_cursor():
            try:
                self.setText('Reading graph…')
                self.repaint()  # Paint before the synchronous Maya queries, without dispatching other input.
                yield
            finally:
                if isValid(self):
                    self.setText(previous)


class ElidedLabel(QtWidgets.QLabel):
    """One line that ends in an ellipsis when it outgrows its width; its owner gives the full text in a tooltip."""

    def __init__(self, text='', parent=None):
        super(ElidedLabel, self).__init__(text, parent)
        self.setTextFormat(QtCore.Qt.PlainText)
        self.setMinimumWidth(0)

    def display_lines(self):
        width = max(1, self.contentsRect().width())
        return [self.fontMetrics().elidedText(self.text(), QtCore.Qt.ElideRight, width)]

    def paintEvent(self, event):
        painter = QtGui.QPainter(self)
        painter.setPen(self.palette().color(self.foregroundRole()))
        lines = self.display_lines()
        height = self.fontMetrics().lineSpacing()
        top = (self.height() - len(lines) * height) // 2
        for index, line in enumerate(lines):
            painter.drawText(QtCore.QRect(0, top + index * height, self.width(), height),
                             QtCore.Qt.AlignLeft | QtCore.Qt.AlignVCenter, line)
        painter.end()


def ui_label(text='', parent=None, label_type=QtWidgets.QLabel):
    label = label_type(text, parent)
    font = label.font()
    font.setWeight(type(font).Medium)
    label.setFont(font)
    label.setStyleSheet('QLabel { color: #ededed; } QLabel:disabled { color: #777777; }')
    return label


def paint_dropdown_arrow(widget):
    painter = QtWidgets.QStylePainter(widget)
    color = widget.palette().buttonText().color()
    shade = 197 if widget.isEnabled() else 119
    color.setRgb(shade, shade, shade)
    painter.setPen(QtCore.Qt.NoPen)
    painter.setBrush(color)
    x, y = widget.width() - 10, widget.height() // 2
    painter.drawPolygon([QtCore.QPoint(x - 4, y - 2), QtCore.QPoint(x + 4, y - 2), QtCore.QPoint(x, y + 3)])


class PresetMenuButton(QtWidgets.QPushButton):
    def paintEvent(self, event):
        painter = QtWidgets.QStylePainter(self)
        option = QtWidgets.QStyleOptionButton()
        self.initStyleOption(option)
        option.text = ''
        painter.drawControl(QtWidgets.QStyle.CE_PushButton, option)
        option.text = self.text()
        option.rect.adjust(0, 0, -12, 0)  # Leave room for the separately painted arrow.
        painter.drawControl(QtWidgets.QStyle.CE_PushButtonLabel, option)
        painter.end()
        paint_dropdown_arrow(self)


class MappedInputsTable(QtWidgets.QTableWidget):
    """Asks for no more height than its minimum; the tab gives it whatever height the window has beyond that."""

    # Reference layout (macOS, Qt logical pixels): an 897-wide window with an 847-wide table.
    CAPTURE_WIDTHS = (62, 186, 206, 259, 134)

    def sizeHint(self):
        return QtCore.QSize(super(MappedInputsTable, self).sizeHint().width(), self.minimumHeight())

    def set_reference_columns(self, widths, fill_column):
        self.automatic_widths = {}
        self.reference_widths = widths
        self.fill_column = fill_column
        header = self.horizontalHeader()
        header.setStretchLastSection(False)
        header.setSectionResizeMode(QtWidgets.QHeaderView.Interactive)
        header.setSectionResizeMode(fill_column, QtWidgets.QHeaderView.Stretch)
        self.fit_reference_columns()

    def status_cell_width(self):
        # Ask the current item style for an unwrapped cell, including its text margins and stylesheet padding.
        labels = (*MISSING_SOURCE_STATES, *USD_ATTENTION_STATES, *WIRED_STATES, 'Not exposed', 'Not mapped', 'USD sample time')
        option = QtWidgets.QStyleOptionViewItem()
        option.initFrom(self)
        option.widget = self
        option.font = self.font()
        option.features = QtWidgets.QStyleOptionViewItem.HasDisplay
        option.text = max(labels, key=self.fontMetrics().horizontalAdvance)
        return self.style().sizeFromContents(QtWidgets.QStyle.CT_ItemViewItem, option, QtCore.QSize(), self).width()

    def fit_reference_columns(self):
        header = self.horizontalHeader()
        # At the reference width, use the reference layout. On wider screens distribute
        # the additional room proportionally; the flexible section takes rounding and any shortfall.
        total = sum(self.reference_widths)
        scale = max(1.0, self.viewport().width() / total)
        self.automatic_widths = {}
        applied = {}
        for column, baseline in enumerate(self.reference_widths):
            if column != self.fill_column:
                width = max(round(baseline * scale), header.sectionSizeHint(column))
                if column == 4:  # Status in the five-column capture view.
                    width = max(width, self.status_cell_width())
                self.setColumnWidth(column, width)
                applied[column] = self.columnWidth(column)
        self.automatic_widths = applied

    def resizeEvent(self, event):
        super(MappedInputsTable, self).resizeEvent(event)
        # A manually resized section stays where the artist put it until the view changes.
        previous = getattr(self, 'automatic_widths', {})
        if previous and all(self.columnWidth(i) == width for i, width in previous.items()):
            self.fit_reference_columns()


class PresetComboBox(QtWidgets.QComboBox):
    def paintEvent(self, event):
        super(PresetComboBox, self).paintEvent(event)
        paint_dropdown_arrow(self)


class TargetCheckmark(QtWidgets.QLabel):
    """Reserve the same square when checked and unchecked, including room for the glyph and border."""

    def sizeHint(self):
        metrics = self.fontMetrics()
        side = max(14, metrics.height() + 2, metrics.horizontalAdvance('✓') + 2)
        return QtCore.QSize(side, side)

    def minimumSizeHint(self):
        return self.sizeHint()


class TargetButton(QtWidgets.QPushButton):
    """A whole-row toggle: a title over a smaller caption, such as a graph over its compounds. Each line ends in an
    ellipsis when it is too long; the row's tooltip gives the full names. The one-line form, for Define's Target list,
    puts a short caption on the title's right."""

    def __init__(self, title_text, caption_text, parent=None, one_line=False):
        super(TargetButton, self).__init__(parent)
        self.setObjectName('connectionTarget')
        self.setAccessibleName(title_text + ' / ' + caption_text)
        self.setCheckable(True)
        self.setAutoDefault(False)
        self.setSizePolicy(QtWidgets.QSizePolicy.Expanding, QtWidgets.QSizePolicy.Fixed)
        self.setStyleSheet('QPushButton#connectionTarget { background: #262626; border: 1px solid transparent; padding: 0px; } '
                          'QPushButton#connectionTarget:hover { background: #434a4e; } '
                          'QPushButton#connectionTarget:checked { background: #4a5b65; border-color: #596f7b; } '
                          'QPushButton#connectionTarget:checked:hover { background: #536974; } '
                          'QPushButton#connectionTarget:focus { border-color: #97adb8; } '
                          # A row that cannot change shows no blue, even checked: its checkmark and names go grey
                          # instead.
                          'QPushButton#connectionTarget:disabled, QPushButton#connectionTarget:checked:disabled '
                          '{ background: #262626; border-color: transparent; }')
        layout = QtWidgets.QHBoxLayout(self)
        layout.setContentsMargins(10, 4, 10, 4)
        layout.setSpacing(8)
        self.marker = marker = TargetCheckmark(self)
        marker.setAlignment(QtCore.Qt.AlignCenter)
        marker.setSizePolicy(QtWidgets.QSizePolicy.Fixed, QtWidgets.QSizePolicy.Fixed)
        marker.setStyleSheet('QLabel { border: 1px solid #a5b0b5; color: #ededed; background: transparent; } '
                             'QLabel:disabled { border-color: #5a5a5a; color: #777777; }')
        layout.addWidget(marker, 0, QtCore.Qt.AlignVCenter)
        text = QtWidgets.QHBoxLayout() if one_line else QtWidgets.QVBoxLayout()
        text.setSpacing(12 if one_line else 0)
        self.title = title = ui_label(title_text, self, ElidedLabel)
        self.caption = caption = QtWidgets.QLabel(caption_text) if one_line else ElidedLabel(caption_text)
        font = adjusted_font(self, -1)
        font.setWeight(type(font).Normal)
        caption.setFont(font)
        caption.setStyleSheet('QLabel { color: #c0c6ca; background: transparent; } QLabel:disabled { color: #777777; }')
        caption.setTextFormat(QtCore.Qt.PlainText)
        title.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
        text.addWidget(title, 1)
        if one_line:  # A short count keeps its width; the title gives way.
            caption.setAlignment(QtCore.Qt.AlignRight | QtCore.Qt.AlignVCenter)
            caption.setVisible(bool(caption_text))
            text.addWidget(caption)
        else:
            caption.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
            text.addWidget(caption)
        layout.addLayout(text, 1)
        lines = title.fontMetrics().lineSpacing() + (0 if one_line else caption.fontMetrics().lineSpacing())
        self.setMinimumHeight(max(lines + (12 if one_line else 8), marker.sizeHint().height() + 8))
        for label in (marker, title, caption):
            label.setAttribute(QtCore.Qt.WA_TransparentForMouseEvents)
        self.toggled.connect(lambda checked: marker.setText('✓' if checked else ''))


class TargetChoiceComboBox(PresetComboBox):
    def wheelEvent(self, event):
        # Scrolling through target fields must never choose a node. The open popup scrolls its own view.
        event.ignore()


def ambiguous_target_slots(alternatives):
    return {index for index, column in enumerate(zip(*alternatives)) if len(set(column)) > 1}


def pick_graph_targets(parent, graph, entries, alternatives, current):
    """Return only a complete assignment offered by the graph. All edits are local until OK."""
    dialog, body = secondary_dialog(parent, 'Choose targets for ' + graph_label(graph))
    px = dialog.layout_pixels
    scroll = QtWidgets.QScrollArea()
    scroll.setWidgetResizable(True)
    scroll.setHorizontalScrollBarPolicy(QtCore.Qt.ScrollBarAlwaysOff)
    scroll.setStyleSheet('QScrollArea { background: #323232; border: 1px solid #252525; }')
    content = QtWidgets.QWidget()
    content.setObjectName('targetFields')
    content.setStyleSheet('QWidget#targetFields { background: #323232; }')
    fields = QtWidgets.QVBoxLayout(content)
    fields.setContentsMargins(*[px(12)] * 4)
    fields.setSpacing(px(16))
    fields.setSizeConstraint(QtWidgets.QLayout.SetMinimumSize)
    fields.setAlignment(QtCore.Qt.AlignTop)
    scroll.setWidget(content)
    body.addWidget(scroll, 1)

    chosen = list(next(iter(alternatives)))
    combos = {}
    for index, (entry, column) in enumerate(zip(entries, zip(*alternatives))):
        names = list(dict.fromkeys(column))
        if len(names) == 1:
            continue
        field = QtWidgets.QVBoxLayout()
        field.setSpacing(px(6))
        label = ElidedLabel('Target for ' + recorded_target_label(entry))
        label.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
        label.setToolTip(label.text())
        field.addWidget(label)
        combo = TargetChoiceComboBox()
        label.setBuddy(combo)
        combo.setAccessibleName(label.text())
        combo.addItem('Choose target…', None)
        for name in names:
            combo.addItem(target_label(name), name)
            combo.setItemData(combo.count() - 1, target_label(name), QtCore.Qt.ToolTipRole)
        combo.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Fixed)
        combo.ensurePolished()
        combo.setMinimumHeight(max(px(28), combo.fontMetrics().height() + 10))
        if current:
            combo.setCurrentIndex(combo.findData(current[index]))
        combos[index] = combo
        field.addWidget(combo)
        fields.addLayout(field)

    conflict = dialog_text(body, 'These targets cannot be used together. Choose a different combination.')
    conflict.setStyleSheet('color: ' + STATUS_YELLOW + ';')
    footer = QtWidgets.QHBoxLayout()
    footer.setSpacing(body.spacing())  # Match Cancel / Use selection in the source picker.
    footer.addStretch()
    cancel, ok = QtWidgets.QPushButton('Cancel'), QtWidgets.QPushButton('OK')
    for button in (cancel, ok):
        button.setAutoDefault(False)
        footer.addWidget(button)
    ok.setDefault(True)
    set_accent(ok, True)
    cancel.clicked.connect(dialog.reject)
    ok.clicked.connect(dialog.accept)
    body.addLayout(footer)

    def update():
        for index, combo in combos.items():
            chosen[index] = combo.currentData()
        valid = tuple(chosen) in alternatives
        ok.setEnabled(valid)
        conflict.setVisible(all(chosen) and not valid)

    for combo in combos.values():
        combo.currentIndexChanged.connect(update)
    update()
    fit_secondary_dialog(dialog, px(570), px(540))
    center_picker(dialog, parent)
    try:
        if dialog_exec(dialog) == QtWidgets.QDialog.Accepted and tuple(chosen) in alternatives:
            return tuple(chosen)
    finally:
        if isValid(dialog):
            dialog.deleteLater()


class TargetChecklist(QtWidgets.QScrollArea):
    """Define's Target list: one-line TargetButton rows on Bifrost Graphs' dark ground. It fits up to four rows,
    then holds at four and a half and scrolls, so the half row shows there is more. A row that can only be a target
    on its own clears the other checks when checked, and checking another clears it."""
    changed = QtCore.Signal()
    FULL_ROWS = 4

    def __init__(self, parent=None):
        super(TargetChecklist, self).__init__(parent)
        self.setWidgetResizable(True)
        self.setHorizontalScrollBarPolicy(QtCore.Qt.ScrollBarAlwaysOff)
        self.setStyleSheet('QScrollArea { background: #1f1f1f; border: none; }')
        content = QtWidgets.QWidget()
        content.setObjectName('targetChecklist')
        content.setStyleSheet('QWidget#targetChecklist { background: #1f1f1f; }')
        self.rows_layout = QtWidgets.QVBoxLayout(content)
        self.rows_layout.setContentsMargins(8, 5, 8, 5)  # One row is as tall as the Graph box beside it.
        self.rows_layout.setSpacing(5)
        self.rows_layout.setAlignment(QtCore.Qt.AlignTop)
        self.setWidget(content)
        self.buttons, self.rows, self.single_height = [], [], 0
        self._quiet = False

    def set_rows(self, rows, checked=(), single_height=0):
        """Each row is (title, caption, tooltip, alone). A list of one row is single_height tall."""
        rows, checked = [tuple(row) for row in rows], set(checked)
        if (rows, checked, single_height) == (self.rows, set(self.checked()), self.single_height):
            return
        for button in self.buttons:
            self.rows_layout.removeWidget(button)
            button.hide()
            button.deleteLater()
        self.buttons, self.rows, self.single_height = [], rows, single_height
        padding = self.rows_layout.contentsMargins()
        for index, (title, caption, tip, _) in enumerate(rows):
            button = TargetButton(title, caption, self.widget(), one_line=True)
            button.setMinimumHeight(max(button.minimumHeight(), single_height - padding.top() - padding.bottom()))
            button.setToolTip(tip)
            button.setChecked(index in checked)
            button.toggled.connect(lambda on, owner=weak_ref(self), index=index:
                                   owner() is not None and owner().toggle(index, on))
            self.rows_layout.addWidget(button)
            button.show()
            self.buttons.append(button)
        self.fit()

    def toggle(self, index, on):
        if self._quiet:
            return
        if on:
            self._quiet = True
            try:
                for other, button in enumerate(self.buttons):
                    if other != index and button.isChecked() and (self.rows[index][3] or self.rows[other][3]):
                        button.setChecked(False)
            finally:
                self._quiet = False
        self.changed.emit()

    def checked(self):
        return [index for index, button in enumerate(self.buttons) if button.isChecked()]

    def titles(self):
        return [row[0] for row, button in zip(self.rows, self.buttons) if not button.isHidden()]

    def show_rows(self, count):
        for i, button in enumerate(self.buttons):
            button.setVisible(i < count or button.isChecked())
        self.fit()

    def set_checked(self, indexes):
        """Check exactly these rows, without the clearing rules a click applies."""
        self._quiet = True
        try:
            for index, button in enumerate(self.buttons):
                button.setChecked(index in indexes)
        finally:
            self._quiet = False

    def fit(self):
        heights = [max(button.minimumHeight(), button.sizeHint().height()) for button in self.buttons if not button.isHidden()]
        padding, gap = self.rows_layout.contentsMargins(), self.rows_layout.spacing()
        shown = heights[:self.FULL_ROWS]
        height = sum(shown) + max(0, len(shown) - 1) * gap + padding.top()
        if len(heights) > self.FULL_ROWS:
            height += gap + heights[self.FULL_ROWS] // 2
        else:
            height += padding.bottom()
        self.setFixedHeight(max(height, self.single_height))


NODE_LINE_ROLE = QtCore.Qt.UserRole + 1


def graph_input_lines(text, metrics, width):
    """Fit a graph exposure list in at most two lines, preferring whole inputs and group.port boundaries."""
    if metrics.horizontalAdvance(text) <= width:
        return [text]
    # Only inspect separators that can fit on the first line, even for a long fan-in list.
    limit = next((i for i in range(len(text)) if metrics.horizontalAdvance(text[:i + 1]) > width), len(text))
    if not limit:
        return [text]
    first_break = None
    for separator in (',', '.', '_'):
        cut = text.rfind(separator, 0, limit) + 1
        if cut:
            first_break = first_break or cut
            if metrics.horizontalAdvance(text[cut:].lstrip()) <= width:
                return [text[:cut], text[cut:].lstrip()]
    cut = first_break or limit
    return [text[:cut].rstrip(), text[cut:].lstrip()]


class NodeLineDelegate(QtWidgets.QStyledItemDelegate):
    """Draw target then port, compact graph inputs, and source labels above their producers."""
    graph_input_column = None

    def editorEvent(self, event, model, option, index):
        # Treat the whole Include cell as the checkbox's hit area. Keep Qt's keyboard handling.
        if (index.column() == 0 and index.flags() & QtCore.Qt.ItemIsUserCheckable
                and index.flags() & QtCore.Qt.ItemIsEnabled and index.data(QtCore.Qt.CheckStateRole) is not None
                and event.type() in (QtCore.QEvent.MouseButtonPress, QtCore.QEvent.MouseButtonRelease,
                                     QtCore.QEvent.MouseButtonDblClick) and event.button() == QtCore.Qt.LeftButton):
            if event.type() == QtCore.QEvent.MouseButtonRelease and option.rect.contains(event.position().toPoint()):
                checked = QtCore.Qt.CheckState(index.data(QtCore.Qt.CheckStateRole)) == QtCore.Qt.Checked
                state = QtCore.Qt.Unchecked if checked else QtCore.Qt.Checked
                return model.setData(index, state.value, QtCore.Qt.CheckStateRole)
            return True
        return super().editorEvent(event, model, option, index)

    def paint(self, painter, option, index):
        text = index.data(QtCore.Qt.DisplayRole) or ''
        node = index.data(NODE_LINE_ROLE)
        if index.column() == 3 and '\n' in text:
            text, node = text.split('\n', 1)
        graph_input = index.column() == self.graph_input_column
        if not node and not graph_input:
            super().paint(painter, option, index)
            return
        options = QtWidgets.QStyleOptionViewItem(option)
        self.initStyleOption(options, index)
        options.text = ''
        widget = options.widget
        style = widget.style() if widget is not None else QtWidgets.QApplication.style()
        style.drawControl(QtWidgets.QStyle.CE_ItemViewItem, options, painter, widget)
        area = style.subElementRect(QtWidgets.QStyle.SE_ItemViewItemText, options, widget)
        margin = style.pixelMetric(QtWidgets.QStyle.PM_FocusFrameHMargin, None, widget) + 1  # As Qt insets item text.
        area = area.adjusted(margin, 0, -margin, 0)
        small = adjusted_font(widget, -1) if widget is not None else options.font
        if graph_input:
            lines = [(small, '#b7b7b7', line) for line in graph_input_lines(text, QtGui.QFontMetrics(small), area.width())]
        elif index.column() == 3:
            lines = [(options.font, '#b7b7b7', text), (small, '#929292', node)]
        else:
            lines = [(small, '#929292', node), (options.font, '#b7b7b7', text)]
        heights = [QtGui.QFontMetrics(font).lineSpacing() for font, _, _ in lines]
        top = area.top() + (area.height() - sum(heights)) // 2
        painter.save()
        for (font, color, line), height in zip(lines, heights):
            painter.setFont(font)
            painter.setPen(QtGui.QColor(color))
            elided = QtGui.QFontMetrics(font).elidedText(line, QtCore.Qt.ElideRight, area.width())
            painter.drawText(QtCore.QRect(area.left(), top, area.width(), height),
                             QtCore.Qt.AlignLeft | QtCore.Qt.AlignVCenter, elided)
            top += height
        painter.restore()


def style_connector_panel(widget):
    widget.setObjectName('connectorPanel')
    widget.setAttribute(QtCore.Qt.WA_StyledBackground, True)
    font = widget.font()
    font.setWeight(type(font).Medium)
    widget.setFont(font)
    widget.setStyleSheet("""
        QWidget#connectorPanel { background-color: #3a3a3a; }
        QLabel { color: #b7b7b7; }
        QComboBox, QPushButton, QLineEdit { color: #ededed; font-weight: 500; }
        QComboBox, QPushButton { background-color: #545454; border: 1px solid #606060; border-radius: 1px; }
        QComboBox { padding: 0px 24px 0px 4px; }
        QComboBox:disabled { color: #777777; background-color: #474747; border-color: #4b4b4b; }
        QComboBox::drop-down { width: 19px; border-left: 1px solid #484848; }
        QPushButton { padding: 0px 4px; }
        QPushButton[mainAction="true"] { font-size: %spt; }
        QComboBox::down-arrow, QPushButton::menu-indicator { image: none; width: 0px; height: 0px; }
        QPushButton:hover { background-color: #606060; }
        QPushButton:pressed { background-color: #484848; }
        QPushButton:disabled { color: #777777; background-color: #474747; border-color: #4b4b4b; }
        QLineEdit { background-color: #1f1f1f; border: 1px solid #171717; padding: 0px 3px; }
        QLineEdit:focus { border-color: #4d8ca3; }
    """ % picker_action_font(widget).pointSizeF() + ACCENT_BUTTON_STYLE)


class ImportSettingsLabel(QtWidgets.QLabel):
    def mouseReleaseEvent(self, event):
        control = self.buddy()
        if isinstance(control, QtWidgets.QCheckBox) and event.button() == QtCore.Qt.LeftButton:
            control.click()
        else:
            super().mouseReleaseEvent(event)


class ImportSettingsPanel(QtWidgets.QWidget):
    """Bifrost's own import options for one mesh or curve input, grouped as its Parameter Editor shows them.
    Fields are rebuilt only when the input or the fields shown change, so an edit keeps its place."""

    changed = QtCore.Signal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self.layout_pixels = getattr(parent, 'layout_pixels', None) or connector_layout_pixels(self)
        self.draft, self.port, self.shape, self.controls = None, None, None, {}
        self.setStyleSheet('QGroupBox { color: #ededed; }')  # The tab's style sheet leaves titles to the palette.
        layout = QtWidgets.QVBoxLayout(self)
        layout.setContentsMargins(0, 0, 0, 0)
        self.heading = ui_label('', self)
        layout.addWidget(self.heading)
        self.body = QtWidgets.QWidget(self)
        groups = QtWidgets.QVBoxLayout(self.body)
        groups.setContentsMargins(0, 0, 0, 0)
        groups.setSpacing(self.layout_pixels(10))
        layout.addWidget(self.body)
        self.note = QtWidgets.QLabel(self)
        self.note.setWordWrap(True)
        layout.addWidget(self.note)
        self.error = QtWidgets.QLabel(self)
        self.error.setTextFormat(QtCore.Qt.PlainText)
        self.error.setWordWrap(True)
        self.error.setStyleSheet('color: #e3b875;')
        self.error.hide()
        layout.addWidget(self.error)

    def bind(self, draft, port):
        """Show one input's settings, or hide when its source has none."""
        row = next((row for row in draft.rows if row['input']['port'] == port), None) if draft and port else None
        families = draft.setting_families(row) if row and row['included'] else []
        if port != self.port:
            self.error.hide()
        self.draft, self.port = (draft, port) if families else (None, None)
        self.setVisible(bool(families))
        if not families:
            return
        values = row['chain']['source'].get('settings', {})
        groups = native_setting_groups(families, values)
        shape = (port, [(title, [field['key'] for field in fields]) for title, fields in groups])
        if shape != self.shape:
            self.rebuild(port, groups)
            self.shape = shape
        self.heading.setText('Import settings for ' + port)
        self.note.setText(self.note_text(len(families)))
        for key, controls in self.controls.items():
            value = values.get(key, native_setting_default(key))
            for control in controls:
                control.blockSignals(True)
                if isinstance(control, QtWidgets.QCheckBox):
                    control.setChecked(value == 'true')
                elif isinstance(control, QtWidgets.QComboBox):
                    control.setCurrentIndex(control.findData(value))
                else:
                    control.setText(value)
                control.blockSignals(False)

    @staticmethod
    def note_text(families):
        # Bifrost's Parameter Editor shows none of these for a port on the graph's input node, as Connect makes.
        return (('Conversion Options apply to a mesh, and the strand options to a curve. ' if families > 1 else '')
                + "These are Bifrost's own import options. Bifrost Graph Connector applies the ones changed here and leaves "
                  'the rest of an existing input as it is.')

    def rebuild(self, port, groups):
        self.controls = {}
        layout = self.body.layout()
        while layout.count():
            widget = layout.takeAt(0).widget()
            if widget is not None:
                widget.hide()
                widget.deleteLater()
        for title, fields in groups:
            box = QtWidgets.QGroupBox(title, self.body)
            form = self.field_grid(box)
            for line, field in enumerate(fields):
                control = self.control(port, field)
                self.add_field(form, line, field['label'], control)
                self.controls.setdefault(field['key'], []).append(control)
            layout.addWidget(box)

    def field_grid(self, container):
        """Use the same columns in every group and keep them stable when sampling changes."""
        container.ensurePolished()
        self.heading.ensurePolished()
        metrics = self.heading.fontMetrics()
        label_width = max(metrics.horizontalAdvance(field['label'])
                          for fields in NATIVE_SETTINGS.values() for field in fields)
        margins = container.contentsMargins()
        px = self.layout_pixels
        form = QtWidgets.QGridLayout(container)
        form.setContentsMargins(max(0, px(16) - margins.left()), px(8), max(0, px(16) - margins.right()), px(10))
        form.setHorizontalSpacing(px(12))
        form.setVerticalSpacing(px(6))
        form.setColumnMinimumWidth(0, label_width)
        form.setColumnStretch(1, 1)
        return form

    def add_field(self, form, row, caption, control):
        label = ImportSettingsLabel(caption, form.parentWidget())
        label.setBuddy(control)
        label.ensurePolished()
        label.setMinimumWidth(label.sizeHint().width())
        form.addWidget(label, row, 0, QtCore.Qt.AlignLeft | QtCore.Qt.AlignVCenter)
        form.addWidget(control, row, 1)
        control.ensurePolished()
        control.setMinimumHeight(max(self.layout_pixels(28), control.fontMetrics().height() + 10))
        if isinstance(control, QtWidgets.QCheckBox):
            control.setAccessibleName(caption)
        else:
            control.setMinimumWidth(self.layout_pixels(220))

    def control(self, port, field):
        key = field['key']
        if field.get('choices') == ON_OFF:
            control = QtWidgets.QCheckBox()
            indicator_palette(control)
            control.toggled.connect(lambda on, c=control: self.edited(port, key, c, 'true' if on else 'false'))
        elif 'choices' in field:
            control = PresetComboBox()
            for choice, label in field['choices']:
                control.addItem(label, choice)
            control.activated.connect(lambda index, c=control: self.edited(port, key, c, c.itemData(index)))
        else:
            control = QtWidgets.QLineEdit()
            control.editingFinished.connect(lambda c=control: self.edited(port, key, c, c.text().strip()))
        return control

    def edited(self, port, key, control, value):
        if self.draft is None or port != self.port or not any(control is item for item in self.controls.get(key, ())):
            return  # A field leaving the panel reports its last text; nothing was edited.
        row = next(row for row in self.draft.rows if row['input']['port'] == port)
        if value == row['chain']['source'].get('settings', {}).get(key, native_setting_default(key)):
            return
        try:
            self.draft.set_setting(port, key, value)
        except ValueError as error:
            self.error.setText(str(error))
            self.error.show()
            self.bind(self.draft, port)
            return
        self.error.hide()
        self.changed.emit()


# =====================================================================================================================
# Define Mapping Presets tab: drop a wired example graph, check its targets, save the mapping as a preset file.
# =====================================================================================================================

class DefineMapping(QtWidgets.QWidget):
    """Capture prepared scene wiring; all editor actions change only JSON/draft data."""
    presets_changed = QtCore.Signal()
    example_ready = QtCore.Signal(object, object, object)

    def __init__(self, parent=None, model=None, capture=None):
        super(DefineMapping, self).__init__(parent)
        self.read_graph_lifetime = None
        self.captured_lifetime = None
        directory = maya_preset_directory() if model is None else None
        self.model = model or PresetEditor(PresetStore(directory, validator=validate_editor_preset))
        self.scene_capture = capture or MappingCapture()
        self.captures, self.graph_path = [], ''
        self.capture_notes, self.capture_all_notes = [], []
        # The checked targets' drafts, in list order; their rows share the table.
        self.active_captures, self.capture_compiled, self.capture_error = [], False, ''
        self.rendered_captures, self.capture_entries = [], []
        self.input_display = {}
        self.capture_columns = None
        style_connector_panel(self)
        self.layout_pixels = connector_layout_pixels(self)
        px = self.layout_pixels
        control_height = main_action_height(self)
        layout = QtWidgets.QVBoxLayout(self)
        layout.setSpacing(0)
        layout.setContentsMargins(12, px(16), 12, px(11))
        header = QtWidgets.QHBoxLayout()
        header.setSpacing(6)
        self.header_label = ui_label('Mapping Preset:', self)
        self.header_label.setMinimumHeight(control_height)
        self.preset_combo = PresetComboBox()
        self.name_edit = QtWidgets.QLineEdit()
        self.name_edit.setPlaceholderText('Preset name')
        self.edit_button = PresetMenuButton('Edit')
        action_type = getattr(QtWidgets, 'QAction', None) or QtGui.QAction  # Qt 5 keeps QAction in QtWidgets.
        self.edit_menu = QtWidgets.QMenu(self)
        self.rename_action = action_type('Rename', self)
        self.save_as_action = action_type('Save as', self)
        self.delete_action = action_type('Delete', self)
        # Create with the final owner; menu-created actions retain menu disposal behavior.
        for action, callback in ((self.rename_action, self.rename),
                                 (self.save_as_action, self.save_as),
                                 (self.delete_action, self.delete)):
            self.edit_menu.addAction(action)
            action.triggered.connect(callback)
        self.edit_button.setMenu(self.edit_menu)
        self.new_button = QtWidgets.QPushButton('New Preset')
        for button in (self.edit_button, self.new_button):
            button.setProperty('mainAction', True)
        self.preset_combo.setMinimumHeight(control_height)
        self.name_edit.setMinimumHeight(control_height)
        self.edit_button.setMinimumSize(px(62), control_height)
        self.new_button.setMinimumSize(px(75), control_height)
        header.setAlignment(QtCore.Qt.AlignVCenter)
        self.preset_controls = QtWidgets.QWidget()
        controls = QtWidgets.QHBoxLayout(self.preset_controls)
        controls.setContentsMargins(0, 0, 0, 0)
        controls.setSpacing(px(12))
        for widget in (self.preset_combo, self.edit_button, self.new_button):
            controls.addWidget(widget, 1 if widget is self.preset_combo else 0)
        header.addWidget(self.header_label)
        header.addWidget(self.preset_controls, 1)
        header.addWidget(self.name_edit, 1)
        layout.addLayout(header)
        layout.addSpacing(px(14))
        capture_row = QtWidgets.QGridLayout()
        capture_row.setHorizontalSpacing(12)
        capture_row.setVerticalSpacing(px(5))
        self.graph_label = ui_label('Graph', self)
        # Plural, since a preset may hold several targets.
        self.compound_label = ui_label('Target Compounds or Nodes', self)
        capture_row.addWidget(self.graph_label, 0, 0, QtCore.Qt.AlignVCenter)
        self.show_all_targets = QtWidgets.QCheckBox('Show All Targets', self)
        indicator_palette(self.show_all_targets)
        self.show_all_targets.hide()
        self.default_target_count = 0
        target_heading = QtWidgets.QHBoxLayout()
        target_heading.addWidget(self.compound_label)
        target_heading.addStretch()
        target_heading.addWidget(self.show_all_targets)
        capture_row.addLayout(target_heading, 0, 1)
        self.graph_drop = GraphDrop()
        capture_row.addWidget(self.graph_drop, 1, 0, QtCore.Qt.AlignTop)
        self.target_list = TargetChecklist(self)
        capture_row.addWidget(self.target_list, 1, 1, QtCore.Qt.AlignTop)
        capture_row.setColumnStretch(0, 1)
        capture_row.setColumnStretch(1, 1)
        layout.addLayout(capture_row)
        layout.addSpacing(px(18))
        self.actions = QtWidgets.QGridLayout()
        self.actions.setHorizontalSpacing(px(12))
        self.actions.setColumnStretch(0, 1)
        self.actions.setColumnStretch(1, 1)
        self.save_button = QtWidgets.QPushButton('Save Preset')
        self.cancel_button = QtWidgets.QPushButton('Cancel')
        for button in (self.save_button, self.cancel_button):
            button.setProperty('mainAction', True)
            button.setProperty('accent', True)
            button.setMinimumSize(px(75), control_height)
            button.setStyleSheet('QPushButton { padding: 0px %dpx; }' % px(ACTION_BUTTON_SIDE_PADDING))
        # Save and Cancel flank the centre line in every mode; a Preview button sits on Save's left.
        self.save_side = QtWidgets.QWidget(self)
        save_row = QtWidgets.QHBoxLayout(self.save_side)
        save_row.setContentsMargins(0, 0, 0, 0)
        save_row.setSpacing(px(12))
        self.actions.addWidget(self.save_side, 0, 0, QtCore.Qt.AlignRight)
        self.actions.addWidget(self.cancel_button, 0, 1, QtCore.Qt.AlignLeft)
        layout.addLayout(self.actions)
        layout.addSpacing(px(11))
        self.wiring_hint = dialog_heading('', self)
        self.wiring_hint.setWordWrap(True)
        self.wiring_hint.setAlignment(QtCore.Qt.AlignCenter)
        self.wiring_hint.setStyleSheet('color: ' + STATUS_YELLOW + ';')
        self.help = QtWidgets.QLabel()
        self.help.setWordWrap(True)
        self.help.setAlignment(QtCore.Qt.AlignCenter)
        self.detail = QtWidgets.QLabel()
        self.detail.setWordWrap(True)
        self.detail.setAlignment(QtCore.Qt.AlignCenter)
        self.help.setTextFormat(QtCore.Qt.PlainText)
        self.detail.setTextFormat(QtCore.Qt.PlainText)
        help_lines = QtWidgets.QVBoxLayout()
        help_lines.setSpacing(px(8))
        help_lines.addWidget(self.wiring_hint)
        help_lines.addWidget(self.help)
        help_lines.addWidget(self.detail)
        layout.addLayout(help_lines)
        layout.addSpacing(px(18))
        self.divider = QtWidgets.QFrame()
        self.divider.setFrameShape(QtWidgets.QFrame.HLine)
        self.divider.setFrameShadow(QtWidgets.QFrame.Plain)
        self.divider.setStyleSheet('color: #202020;')
        layout.addWidget(self.divider)
        layout.addSpacing(px(15))
        self.heading = ui_label(parent=self)
        self.value_count_label = QtWidgets.QLabel(self)
        table_heading = QtWidgets.QHBoxLayout()
        table_heading.addWidget(self.heading, 1)
        table_heading.addWidget(self.value_count_label)
        layout.addLayout(table_heading)
        layout.addSpacing(px(5))
        self.table = MappedInputsTable()
        self.table.setEditTriggers(QtWidgets.QAbstractItemView.NoEditTriggers)
        self.table.setSelectionMode(QtWidgets.QAbstractItemView.NoSelection)
        self.table.setFocusPolicy(QtCore.Qt.NoFocus)
        self.table.setShowGrid(False)
        self.table.setFrameShape(QtWidgets.QFrame.NoFrame)
        self.table.setAlternatingRowColors(True)
        self.table.setFont(adjusted_font(self, -1))
        self.table.setItemDelegate(NodeLineDelegate(self.table))
        header = self.table.horizontalHeader()
        header.setFont(self.font())
        text_inset = self.table.style().pixelMetric(QtWidgets.QStyle.PM_FocusFrameHMargin, None, self.table) + 1
        inset = max(4, text_inset)
        self.table.setStyleSheet('QTableWidget { background-color: #1f1f1f; alternate-background-color: #262626; color: #b7b7b7; }'
                                'QTableWidget::item { border: none; padding: 0px ' + str(inset - text_inset) + 'px; }'
                                'QHeaderView::section { border: none; padding: 4px ' + str(inset) + 'px; '
                                'background-color: #313131; color: #b7b7b7; }')
        self.table.verticalHeader().hide()
        self.table.verticalHeader().setDefaultSectionSize(max(30, 2 * self.table.fontMetrics().height() + 4))
        header.setDefaultAlignment(QtCore.Qt.AlignLeft | QtCore.Qt.AlignVCenter)
        header.setFixedHeight(max(px(29), self.fontMetrics().height() + 8))
        self.table.setMinimumHeight(246)
        layout.addWidget(self.table, 1)  # Height the window gains goes here in every mode, so the rows above never spread apart.
        save_row.addWidget(self.save_button)
        self.table.itemChanged.connect(self.capture_inclusion_changed)
        self.preset_combo.currentIndexChanged.connect(self.choose_preset)
        self.name_edit.textChanged.connect(self.name_changed)
        self.name_edit.editingFinished.connect(self.finish_name_edit)
        self.target_list.changed.connect(self.targets_changed)
        self.show_all_targets.toggled.connect(self.target_filter_changed)
        # Let the native drag finish and release its cursor before starting work on Maya's UI thread.
        self.graph_drop.graph_dropped.connect(self.drop_graph, QtCore.Qt.QueuedConnection)
        self.new_button.clicked.connect(self.new)
        self.save_button.clicked.connect(self.save)
        self.cancel_button.clicked.connect(self.cancel_new)
        self.render()
        if self.model.errors:
            self.warn('Some preset files could not be loaded:\n' + '\n'.join(self.model.errors))

    def warn(self, message):
        ask(self, 'Mapping Presets', str(message), ['OK'], warning=True)

    @property
    def active_capture(self):
        """The sole checked target's draft; None for none, or for several."""
        return self.active_captures[0] if len(self.active_captures) == 1 else None

    def drop_height(self):
        """The Graph box's height, which a Target list of one row matches."""
        return max(self.graph_drop.minimumHeight(), self.graph_drop.sizeHint().height())

    def set_capture_columns(self, capture):
        """Resize only on a change of view, so an artist's own column widths survive each render."""
        if capture != self.capture_columns:
            self.capture_columns = capture
            self.table.itemDelegate().graph_input_column = 2 if capture else 1
            labels = (['Include', 'Compound/Node Input', 'Graph Input', 'Source', 'Status'] if capture else
                      ['Compound/Node Input', 'Graph Input', 'Node Type', 'Node Attribute'])
            self.table.setColumnCount(len(labels))
            self.table.setHorizontalHeaderLabels(labels)
            if capture:
                self.table.set_reference_columns(self.table.CAPTURE_WIDTHS, 3)
            else:
                self.table.set_reference_columns((183, 183, 153, 273), 3)
            line = self.table.fontMetrics().height()  # Capture rows are taller, for the gap around each Settings button.
            row_height = self.layout_pixels(34 if capture else 30)
            self.table.verticalHeader().setDefaultSectionSize(max(row_height, 2 * line + 4))

    def render(self):
        require_editor_preset_format(self.model.draft)
        m = self.model
        has_mapping = bool(m.draft['mappings'] or m.draft['sources'])  # A USD object has no mappings.
        self.set_capture_columns(bool(self.active_captures) or not has_mapping)
        selected_capture_row = self.table.currentRow()
        # A check box click leaves the current row where it was; rendering must not scroll the table back to it.
        scroll = (self.table.verticalScrollBar().value()
                  if self.active_captures and self.active_captures == self.rendered_captures else None)
        new = m.selected is None
        self.header_label.setText('Mapping Preset Name:' if new else 'Mapping Preset:')
        self.header_label.setMinimumWidth(self.layout_pixels(128 if new else 93))
        self.preset_combo.blockSignals(True)
        self.preset_combo.clear()
        self.preset_combo.addItems(sorted(m.presets))
        self.preset_combo.setCurrentText(m.selected or '')
        self.preset_combo.blockSignals(False)
        for widget in (self.preset_controls, self.preset_combo, self.edit_button, self.new_button):
            widget.setVisible(not new)
        self.name_edit.blockSignals(True)
        # The field can hold a space while the artist starts the next word.
        if self.name_edit.text().rstrip(' ') != m.draft['name']:
            self.name_edit.setText(m.draft['name'])
        self.name_edit.blockSignals(False)
        self.name_edit.setVisible(new)
        show_cancel = new and bool(m.presets)
        self.cancel_button.setVisible(show_cancel)
        self.actions.removeWidget(self.save_side)
        self.actions.addWidget(self.save_side, 0, 0, 1, 1 if show_cancel else 2,
                               QtCore.Qt.AlignRight if show_cancel else QtCore.Qt.AlignHCenter)
        self.save_as_action.setEnabled(self.can_save_capture())
        self.save_button.setEnabled(self.can_save_capture() and m.dirty)
        # On a saved preset with nothing to save, New Preset is the next step, so it is the blue one.
        set_accent(self.new_button, not new and not self.save_button.isEnabled())
        self.compound_label.setEnabled(bool(self.captures))
        self.target_list.setEnabled(bool(self.captures))
        if not self.captures:  # A saved preset's targets, checked and fixed until a graph is dropped.
            labels = saved_target_labels(m.draft) if has_mapping else []
            tip = 'Drop a graph to redefine {}.'.format('this target' if len(labels) == 1 else 'these targets')
            self.target_list.set_rows([(label, '', tip, False) for label in labels], range(len(labels)),
                                      self.drop_height())
        visible_targets = bool(self.target_list.titles())
        self.compound_label.setVisible(visible_targets)
        self.target_list.setVisible(visible_targets)
        self.graph_drop.setText(self.graph_path.rsplit('|', 1)[-1] if self.graph_path else
                                'Drop graph here to {} mapping'.format('define' if new else 'redefine'))
        self.graph_drop.setToolTip(self.graph_path)
        name = m.draft['name']
        self.heading.setText('Mapped Inputs' + (' for ' + name if name else ''))
        if self.active_captures:
            self.render_capture(selected_capture_row)
            self.rendered_captures = list(self.active_captures)
            if scroll is not None:
                self.table.verticalScrollBar().setValue(scroll)
            return
        self.rendered_captures = []
        self.value_count_label.hide()
        self.wiring_hint.hide()
        self.help.show()
        mappings = m.draft['mappings']
        self.table.blockSignals(True)
        self.table.clearContents()
        self.table.setSelectionMode(QtWidgets.QAbstractItemView.NoSelection)
        roles = {role['id']: role for role in m.draft['sources']}
        nodes = {entry['id']: recorded_target_label(entry) for entry in m.draft.get('targets', ())}
        entries = []  # Values, tooltips, target name and optional editable Stage binding.
        for mapping in mappings:
            role = roles[mapping['source']]
            node_label = (', '.join(role['node_types']) if value_role(role) and 'node_types' in role else role['label'])
            if role.get('provider') == 'bifrost':
                node_label = (role.get('output_type_name') or 'Bifrost output').rsplit(',', 1)[-1]
            if not value_role(role) and role['nodes'].get('shape'):
                node_label += ' ' + mapping['node'].title()
            target_ports = mapping['port']
            values = [target_ports, mapping['graph_port'], node_label, readable_name(mapping['attribute'] or '')]
            if usd_attribute_role(role):
                values[1:] = ['—', 'USD reader', role['property']]
            node = nodes.get(mapping.get('target'), '')
            entries.append((values, [node + '.' + target_ports if node else target_ports] + values[1:3]
                            + [mapping['attribute'] or ''], node, None))
        # A USD pair's two inputs follow their object's mappings, or end the list for a USD-only object.
        labels, last = object_role_labels(m.draft['sources']), {}
        for index, mapping in enumerate(mappings):
            last[mapping['source']] = index
        pairs = [role for role in m.draft['sources'] if role.get('usd')]
        for role in sorted(pairs, key=lambda role: -last.get(role['id'], len(mappings))):
            usd, root = role['usd'], 'The USD pick feeds this input at the graph root, not through a graph input.'
            node = nodes.get(usd.get('target'), '')
            rows = [([usd['stage'], '—', 'USD stage', 'Paired with ' + labels[role['id']]], [usd['stage'], root, 'USD stage', ''], node, usd),
                    ([usd['prim'], '—', 'USD prim', usd.get('prim_type') or 'Any prim'], [usd['prim'], root, 'USD prim', ''], node, None)]
            if 'time' in usd:
                rows.append(([usd['time'], '—', 'USD sample time', 'Scene control'],
                             [usd['time'], 'Existing values and connections are preserved; controls belong to the scene.',
                              'USD sample time', 'Not stored as a preset value.'], node, None))
            position = last[role['id']] + 1 if role['id'] in last else len(entries)
            entries[position:position] = rows
        self.table.setRowCount(len(entries))
        for row, (values, tips, node, stage_binding) in enumerate(entries):
            for column, value in enumerate(values):
                item = QtWidgets.QTableWidgetItem(value)
                item.setToolTip(tips[column] or value)
                if column == 0 and node:
                    item.setData(NODE_LINE_ROLE, node)
                self.table.setItem(row, column, item)
            if stage_binding:
                cell, line, button = self.table_button_cell(row, 2, 'Settings…')
                button.setToolTip('USD stage settings for ' + stage_binding['stage'])
                button.clicked.connect(lambda checked=False, binding=stage_binding: self.edit_saved_stage(binding))
                line.addWidget(ElidedLabel('USD stage', cell), 1)
                self.table.setCellWidget(row, 2, cell)
        self.table.blockSignals(False)
        name_prompt = self.name_prompt()
        choosing_targets = bool(self.captures) and not self.target_list.checked()
        if choosing_targets and not self.target_list.titles():
            message = 'Use Show All Targets to choose an input to map.'
        elif choosing_targets and not name.strip():
            message = 'Enter a preset name and choose the target(s) to map'
        elif name_prompt and (self.captures or has_mapping or name):
            message = name_prompt
        elif self.captures and not has_mapping:
            message = 'Choose the targets to map.'
        elif not has_mapping:
            message = 'Drop a Bifrost graph.' if name else 'Enter a preset name and drop a Bifrost graph.'
        elif not m.valid:
            message = 'Drop the graph again to refresh this mapping.'
        elif m.dirty:
            message = 'Ready to save this mapping.'
        else:
            message = 'Mapping is defined for {}.'.format(name)
        self.help.setTextFormat(QtCore.Qt.PlainText)
        self.help.setText(message)
        needs_attention = bool(name.strip() and name_prompt) or (not choosing_targets and has_mapping and not m.valid)
        self.help.setStyleSheet('color: ' + STATUS_YELLOW + ';' if needs_attention else '')
        detail = ''
        if self.capture_notes:
            # An inspection note can concern an optional route or the graph itself, even when the preset can save.
            reasons = list(dict.fromkeys(note['detail'] for note in self.capture_notes))
            detail = reasons[0]
            if len(reasons) > 1:
                detail += '\nSee the Script Editor for all {} capture notes.'.format(len(reasons))
        self.detail.setText(detail)
        self.detail.setVisible(bool(detail))

    def can_save_capture(self):
        return self.model.valid and (not self.active_captures or self.capture_compiled)

    def name_prompt(self):
        name = self.model.draft['name']
        if not name.strip():
            return 'Enter a preset name to save.'
        try:
            preset_filename(name)
        except ValueError as error:
            return str(error)
        return ''

    def blocked_capture_help(self, entries):
        """Explain the first blocking target. Other checked targets can already have usable mappings."""
        reasons = self.capture_error.removeprefix('Capture is incomplete:\n').splitlines()
        reason = reasons[0] if reasons else 'Review the selected inputs below.'
        if reason != 'Include at least one supported input.':
            return reason, False
        included = {draft for draft, row, _, _ in entries if row['included']}
        target = next(draft for draft in self.active_captures if draft not in included)
        name = target_node_name(target)
        several = len(self.active_captures) > 1
        rows = [(row, state) for draft, row, _, state in entries if draft is target]
        if all(same_graph_output(row) for row, _ in rows):
            port = next((row['input']['port'] for row in target.rows if input_wiring(row) == 'value'
                         and fillable_type(row['input']['type'])), None)
            if port:
                action = f'Expose {name}.{port} as a graph input, connect a source in Maya, and drop the graph again'
                return action + (', or uncheck this target.' if several else '.'), True
        if target.needs_maya_wiring:
            port = next((port for row, (status, _, _) in rows if status in MISSING_SOURCE_STATES
                         for port in unwired_graph_ports(row)), None)
            if port:
                action = f'connect a source to graph input {port} in Maya'
            else:
                destination = 'one of its inputs' if several else f'an input on {name}'
                action = f'connect a source to {destination} in Bifrost'
            if several:
                return f'Uncheck {name}, or {action} and drop the graph again.', True
            return action[0].upper() + action[1:] + ', then drop the graph again.', True
        for row, (status, _, _) in rows:
            if status == RETAINED_PRIM_STATUS:
                return 'Click Include beside {} to map its USD source.'.format(row['input']['port']), False
            if status == 'Choose prim type':
                return 'Choose a prim type for {}.'.format(row['usd']['prim']), False
        # Name a specific usable row when the table contains several targets.
        port = next((row['input']['port'] for row, (_, _, left_out) in rows
                     if not left_out and row['status'] == 'complete'), None)
        if port:
            if several:
                return f'Click Include beside {name}.{port}, or uncheck {name}.', False
            return f'Click Include beside {port} to map it.', False
        hint = next((hint for _, (status, hint, _) in rows if status in USD_ATTENTION_STATES and hint), '')
        if not hint:
            hint = next((hint for _, (status, hint, _) in rows if status in MISSING_SOURCE_STATES and hint), '')
        if several:
            return f'{name}: {hint or "Change its wiring and drop the graph again."} Or uncheck this target.', False
        return hint or 'Change the target wiring and drop the graph again.', False

    def render_capture(self, selected=None):
        drafts = self.active_captures
        selected = self.table.currentRow() if selected is None else selected
        several = len(drafts) > 1  # With several targets, each row names its node.
        entries = []
        value_count = 0
        value_only = []
        displays = {draft: self.input_display.get(draft.target['compound'], {}) for draft in drafts}
        for draft in drafts:
            order = {port: n for n, port in enumerate(displays[draft].get('order', ()))}
            rows = sorted(draft.rows, key=lambda row: order.get(row['input']['port'], len(order)))
            pairs = draft.usd_pairs()
            value_ports = []
            first_entry = len(entries)
            for row in rows:
                if row.get('usd_sample') or same_graph_output(row) and not row.get('usd_reader_issue'):
                    continue
                state = draft.row_state(row, pairs)
                if state[0] == 'Value':
                    value_ports.append(row['input']['port'])
                else:
                    entries.append((draft, row, pairs, state))
            value_count += len(value_ports)
            if value_ports and len(entries) == first_entry:
                value_only.append((target_node_name(draft), value_ports))
        self.capture_entries = [(draft, row) for draft, row, _, _ in entries]
        self.value_count_label.setText('1 input uses its own value' if value_count == 1 else
                                       f'{value_count} inputs use their own values')
        self.value_count_label.setVisible(bool(value_count))
        unwired_ports = set()
        omitted_usd_pairs = set()
        self.table.blockSignals(True)
        try:
            self.table.clearContents()
            # No row highlight: a row's settings open from its own button, so a row is never chosen.
            self.table.setSelectionMode(QtWidgets.QAbstractItemView.NoSelection)
            self.table.setRowCount(len(entries) + len(value_only))
            for index, (draft, row, pairs, (status, hint, left_out)) in enumerate(entries):
                port = row['input']['port']
                node = target_node_name(draft) if several else ''
                exposures = displays[draft].get('exposures', {})
                usd = row.get('usd', {})
                opener = usd.get('opener') if usd.get('half') == 'stage' else None
                graph_input = 'open_USD_stage' if opener else ', '.join(exposures.get(port, ())) or '—'
                source = draft.source_text(row, pairs)
                if status in MISSING_SOURCE_STATES:
                    unwired_ports.update(unwired_graph_ports(row))
                elif status in OMITTED_USD_STATES:
                    omitted_usd_pairs.add((draft, row['usd']['prim']))
                for column, value in enumerate(('', port, graph_input, source, status)):
                    item = QtWidgets.QTableWidgetItem(value)
                    detail = (node + '.' + port + '\n' if node else '') + row['detail']
                    tooltip = detail if column == 1 else value
                    if hint and (column == 4 or status != 'Wired'):
                        tooltip = hint
                    item.setToolTip(opener.lstrip('/') + '.stage' if column == 2 and opener else tooltip)
                    if column == 0 and (row.get('shared_prims') or row.get('usd', {}).get('half') == 'stage'
                                        and row['usd'].get('retained_path')):
                        item.setFlags(QtCore.Qt.ItemIsEnabled)
                        item.setCheckState(QtCore.Qt.Checked if row['included'] else QtCore.Qt.Unchecked)
                        item.setToolTip('Use Include on each prim path that shares this Stage.' if row.get('shared_prims')
                                        else 'Use Include on the prim path to map this Stage.')
                    elif column == 0 and same_graph_output(row):
                        item.setFlags(QtCore.Qt.ItemIsEnabled)
                        item.setText('—')
                        item.setToolTip(hint or 'Edit this internal connection in Bifrost.')
                    elif column == 0:
                        if left_out:  # Nothing to include until it is wired: it is left out.
                            item.setFlags(item.flags() & ~QtCore.Qt.ItemIsUserCheckable & ~QtCore.Qt.ItemIsEnabled)
                        else:
                            item.setFlags(item.flags() | QtCore.Qt.ItemIsUserCheckable)
                        item.setCheckState(QtCore.Qt.Checked if row['included'] else QtCore.Qt.Unchecked)
                    if column == 1 and node:
                        item.setData(NODE_LINE_ROLE, node)
                    if column == 4:
                        if status in WIRED_STATES:
                            item.setForeground(QtGui.QBrush(QtGui.QColor(STATUS_GREEN)))
                        elif status == 'Stage unwired':
                            item.setForeground(QtGui.QColor('white'))
                        elif (status in MISSING_SOURCE_STATES or status in USD_ATTENTION_STATES
                              or row['included'] and status not in ('Not mapped', RETAINED_PRIM_STATUS, MATCHED_PRIM_STATUS)):
                            item.setForeground(QtGui.QBrush(QtGui.QColor(STATUS_YELLOW)))
                    self.table.setItem(index, column, item)
                self.render_source_widget(index, draft, row, pairs)
            for index, (name, ports) in enumerate(value_only, start=len(entries)):
                summary = '1 input uses its own value' if len(ports) == 1 else f'{len(ports)} inputs use their own values'
                for column, text in enumerate(('', name, '—', summary, 'Value')):
                    item = QtWidgets.QTableWidgetItem(text)
                    item.setFlags(QtCore.Qt.ItemIsEnabled)
                    item.setToolTip(f'{name}: ' + ', '.join(ports))
                    self.table.setItem(index, column, item)
            if entries:
                self.table.setCurrentCell(min(max(0, selected), len(entries) - 1), 1)
        finally:
            self.table.blockSignals(False)
        name_prompt = self.name_prompt()
        needs_wiring = False
        count = sum(row['included'] for _, row in self.capture_entries)
        text_format = QtCore.Qt.PlainText
        if name_prompt:
            message = name_prompt
        elif not self.capture_compiled:
            message, needs_wiring = self.blocked_capture_help(entries)
        elif not self.model.dirty:
            message = 'Mapping matches the saved preset.'
        else:
            message = 'Ready to save {} {}.'.format(count, 'input' if count == 1 else 'inputs')
            notices = []
            if unwired_ports:
                count_unwired = len(unwired_ports)
                if count_unwired == 1:
                    notices.append('1 graph input has no incoming connection in Maya. '
                                   'Connect a source attribute to it and drop the graph again.')
                else:
                    notices.append(f'{count_unwired} graph inputs have no incoming connection in Maya. '
                                   'Connect a source attribute to each and drop the graph again.')
            if omitted_usd_pairs:
                count_usd = len(omitted_usd_pairs)
                subject = 'USD pair is' if count_usd == 1 else 'USD pairs are'
                notices.append(f'{count_usd} {subject} left out.')
            if notices:
                message += f' <span style="color: {STATUS_YELLOW}">{" ".join(notices)}</span>'
                text_format = QtCore.Qt.RichText
        self.wiring_hint.setVisible(needs_wiring)
        if needs_wiring:
            self.wiring_hint.setText(message)
        self.help.setVisible(not needs_wiring)
        self.help.setStyleSheet('color: ' + STATUS_YELLOW + ';' if not self.can_save_capture() else '')
        self.help.setTextFormat(text_format)
        self.help.setText(message)
        prim_notes = []
        for draft, row, pairs, _ in entries:
            usd = row.get('usd', {})
            if usd.get('half') != 'prim' or not usd.get('retained_path'):
                continue
            pair = pairs[usd['prim']]
            if pair.get('matched_file'):
                action = 'Included' if row['included'] else 'Left unchecked'
                prim_notes.append('{} {} from {} for {}.'.format(action, usd['retained_path'],
                                  os.path.basename(pair['matched_file']), usd['prim']))
            elif not row['included']:
                prim_notes.append('No unique saved Stage match for {}. Check Include beside {} to choose a source later.'.format(
                    usd['retained_path'], usd['prim']))
        self.detail.setText('\n'.join(prim_notes))
        self.detail.setVisible(bool(prim_notes))

    def table_button_cell(self, index, column, button_label):
        cell = QtWidgets.QWidget(self.table)
        line = QtWidgets.QHBoxLayout(cell)
        line.setContentsMargins(4, 2, 8, 2)
        line.setSpacing(8)  # Same button-to-label spacing as the Make Connections object row.
        item = self.table.item(index, column)
        source = item.text()
        item.setData(QtCore.Qt.AccessibleTextRole, source)
        item.setText('')  # The cell widget draws the source.
        button = QtWidgets.QPushButton(button_label, cell)
        button.setAutoDefault(False)
        button.setFont(self.table.font())
        button.setStyleSheet('QPushButton { padding: %dpx %dpx; }' % (self.layout_pixels(2), self.layout_pixels(8)))
        line.addWidget(button, 0, QtCore.Qt.AlignVCenter)
        return cell, line, button

    def render_source_widget(self, index, draft, row, pairs):
        """Place the applicable settings or USD control in the Source cell."""
        pair = pairs.get(row.get('usd', {}).get('prim'))
        chooser = pair and pair['choices'] is not None
        stage_settings = row.get('usd', {}).get('half') == 'stage' and pair and not pair['problem']
        prim_choice = (pair and pair.get('declare_type') and row['usd']['half'] == 'prim'
                       and (not pair.get('retained_path') or row['included']))
        if not prim_choice and not stage_settings and not (row['included'] and (draft.setting_families(row) or draft.widens(row))):
            self.table.removeCellWidget(index, 3)
            return
        if prim_choice:
            button_label = 'Choose prim type…' if pair['prim_type'] is None else pair['prim_type'] or 'Any prim'
        else:
            button_label = 'Settings…'
        cell, line, button = self.table_button_cell(index, 3, button_label)
        item = self.table.item(index, 3)
        source = item.data(QtCore.Qt.AccessibleTextRole)
        if prim_choice:
            button.setEnabled(not pair['problem'] and not pair['pending'])
            button.setToolTip('Choose the type of USD prim the compound reads.')
            button.clicked.connect(lambda checked=False, editor=weak_ref(self), key=pair['prim']:
                                   editor() is not None and editor().choose_prim_type(draft, key))
            if chooser and row.get('shared_stage'):
                self.add_pair_choice(line, pair, draft)
            if pair.get('retained_path'):
                path_label = ElidedLabel(source, cell)
                path_label.setToolTip(source)
                line.addWidget(path_label, 1)
            elif not (chooser and row.get('shared_stage')):
                line.addStretch(1)
        else:
            port = row['input']['port']
            button.setToolTip(('USD stage settings for ' if stage_settings else 'Import settings for ') + port)
            button.clicked.connect(lambda checked=False, editor=weak_ref(self), port=port, draft=draft:
                                   editor() is not None and editor().open_settings(port, draft))
            if stage_settings and chooser and not row.get('shared_prims'):
                self.add_pair_choice(line, pair, draft)
            label = ElidedLabel(source, cell)
            label.setFont(self.table.font())
            label.setToolTip(item.toolTip())
            line.addWidget(label, 1)
        self.table.setCellWidget(index, 3, cell)

    def add_pair_choice(self, line, pair, draft):
        choices = [None] + [role['key'] for role in pair['choices']] + ['own']
        current = 'own' if pair['own'] else pair['role']['key'] if pair['role'] else None
        combo = PresetComboBox(line.parentWidget())
        combo.setFont(self.table.font())
        combo.addItems(['Choose its object…'] + [role['label'] for role in pair['choices']]
                       + ['Its own object'])
        combo.setCurrentIndex(choices.index(current) if current in choices else 0)
        combo.setToolTip('Choose the object this USD pair belongs to.')
        combo.activated.connect(lambda chosen, editor=weak_ref(self), prim=pair['prim'], draft=draft:
                                editor() is not None and editor().choose_pair_object(prim, choices[chosen], draft))
        line.addWidget(combo, 1)

    def checked_draft(self, draft):
        """A checked target's draft: the one named, or else the sole one; None once it is no longer checked."""
        draft = self.active_capture if draft is None else draft
        return draft if any(item is draft for item in self.active_captures) else None

    def choose_pair_object(self, prim_port, choice, draft=None):
        draft = self.checked_draft(draft)
        if draft is None:
            return
        draft.set_pairing(prim_port, choice)
        pair = draft.usd_pairs()[prim_port]
        if choice is not None and pair['prim_type'] is not None and not pair['pending']:
            draft.set_included(pair['prim'], True)
        self.capture_edited()

    def choose_prim_type(self, draft, key):
        if self.checked_draft(draft) is None:
            return
        pair = draft.usd_pairs()[key]
        current = pair['prim_type']
        try:
            from pxr import Tf, Usd
            schemas = {Usd.SchemaRegistry.GetSchemaTypeName(t) for t in Tf.Type.Find(Usd.Typed).GetAllDerivedTypes()}
        except ImportError:
            schemas = set()  # A type name can still be entered without the registry.
        custom_choice = 'Custom type…'
        choices = ['Any prim', custom_choice] + sorted(filter(None, schemas | {current}))
        if current is None:
            choices.insert(0, 'Choose prim type…')
        dialog, layout = secondary_dialog(self, 'USD prim type')
        group = QtWidgets.QVBoxLayout()
        group.setSpacing(dialog.layout_pixels(6))
        label = dialog_text(group, 'Prim type for ' + pair['prim'])
        field = PresetComboBox(dialog)
        label.setBuddy(field)
        field.addItems(choices)
        field.setCurrentIndex(choices.index(current) if current in choices else 0)
        group.addWidget(field)
        layout.addLayout(group)
        field.ensurePolished()
        field.setMinimumHeight(max(dialog.layout_pixels(28), field.fontMetrics().height() + 10))
        custom_name = QtWidgets.QLineEdit(dialog)
        custom_name.setAccessibleName('Custom USD prim type')
        custom_name.setPlaceholderText('Enter a USD prim type name')
        if current and current not in schemas:
            custom_name.setText(current)
        custom_name.setMinimumHeight(field.minimumHeight())
        group.addWidget(custom_name)
        custom_name.hide()

        def show_custom_name(choice):
            custom_name.setVisible(choice == custom_choice)
            if choice == custom_choice:
                custom_name.setFocus()
            dialog.resize(dialog.width(), dialog.minimumSizeHint().height())

        field.currentTextChanged.connect(show_custom_name)
        dialog_buttons(dialog, layout, ['OK', 'Cancel'], default='OK')
        accepted = exec_secondary_dialog(dialog) == QtWidgets.QDialog.Accepted
        value = custom_name.text() if field.currentText() == custom_choice else field.currentText()
        dialog.deleteLater()
        if not accepted or value == 'Choose prim type…' or self.checked_draft(draft) is None:
            return
        value = value.strip()
        try:
            if not value:
                raise ValueError('Enter a USD prim type name or select Any prim.')
            draft.set_prim_type(key, '' if value == 'Any prim' else value)
            draft.set_included(pair['prim'], True)
        except ValueError as error:
            self.warn(str(error))
            return
        self.capture_edited()

    def stage_settings_dialog(self, port, read_only, apply):
        dialog, layout = secondary_dialog(self, 'Settings for ' + port)
        checkbox = QtWidgets.QCheckBox('Open USD stage as read-only', dialog)
        checkbox.setFont(adjusted_font(dialog, 2))
        checkbox.setChecked(read_only)
        layout.addWidget(checkbox)
        dialog_text(layout, 'Protects the stage from edits in Bifrost. Applies when Connect creates an opener for this stage.')
        dialog_buttons(dialog, layout, ['OK', 'Cancel'], default='OK')
        fit_secondary_dialog(dialog, dialog.layout_pixels(390))
        dialog.accepted.connect(lambda: apply(checkbox.isChecked()))
        return dialog

    def edit_saved_stage(self, binding):
        preset = self.model.draft
        port = binding['stage']

        def apply(read_only):
            if self.model.draft is not preset:
                return
            for role in preset['sources']:
                usd = role.get('usd')
                if usd and usd['stage'] == port and usd.get('target') == binding.get('target'):
                    if read_only:
                        usd.pop('read_only', None)
                    else:
                        usd['read_only'] = False
            self.render()

        dialog = self.stage_settings_dialog(port, binding.get('read_only', True), apply)
        try:
            dialog_exec(dialog)
        finally:
            if isValid(dialog):
                dialog.deleteLater()

    def settings_dialog(self, port, draft=None):
        """Build the settings dialog for a captured Stage or geometry input. OK keeps the edits."""
        draft = self.checked_draft(draft)
        row = next(row for row in draft.rows if row['input']['port'] == port)
        if row.get('usd', {}).get('half') == 'stage':
            def apply(read_only):
                if self.checked_draft(draft) is not None:
                    draft.stage_read_only[port] = read_only
                    self.settings_closed(port, draft)
            return self.stage_settings_dialog(port, draft.stage_read_only[port], apply)
        dialog, layout = secondary_dialog(self, 'Settings for ' + port)
        dialog.setStyleSheet(dialog.styleSheet() + ' QCheckBox, QGroupBox { font-size: %spt; }'
                             % adjusted_font(dialog, 2).pointSizeF())
        saved = draft.geometry_state(port)
        dialog.settings = panel = ImportSettingsPanel(dialog)

        def fit_settings():
            if isValid(dialog):
                fit_secondary_dialog(dialog, dialog.layout_pixels(520))

        def bind_settings():
            panel.bind(draft, port)
            fit_settings()
            QtCore.QTimer.singleShot(0, fit_settings)

        dialog.takes = None
        if draft.widens(row):  # A captured single mesh or curve may take either kind, for a compound that accepts both.
            px = dialog.layout_pixels
            form = QtWidgets.QHBoxLayout()
            form.setContentsMargins(0, px(8), 0, px(6))
            form.setSpacing(px(8))
            label = QtWidgets.QLabel('Accepts', dialog)
            dialog.takes = takes = PresetComboBox(dialog)
            label.setBuddy(takes)
            takes.addItem(input_use_label(draft.observed_row(port)))
            takes.addItem('Mesh or curve')
            takes.setCurrentIndex(1 if draft.widened(port) else 0)
            takes.activated.connect(lambda index: (draft.set_widened(port, index == 1), bind_settings()))
            takes.ensurePolished()
            takes.setMinimumHeight(max(px(28), takes.fontMetrics().height() + 10))
            form.addWidget(label)
            form.addWidget(takes)
            form.addStretch(1)
            layout.addLayout(form)
        panel.changed.connect(bind_settings)  # A sampling mode shows its own fields; Mesh or curve shares one.
        layout.addWidget(panel)
        layout.addStretch()
        dialog_buttons(dialog, layout, ['OK', 'Cancel'], default='OK')
        bind_settings()

        def closed(result, editor=weak_ref(self)):
            if result != QtWidgets.QDialog.Accepted:
                draft.restore_geometry_state(port, saved)
            if editor() is not None:
                editor().settings_closed(port, draft)

        dialog.finished.connect(closed)
        return dialog

    def open_settings(self, port, draft=None):
        if self.checked_draft(draft) is None:
            return
        dialog = self.settings_dialog(port, draft)
        try:
            dialog_exec(dialog)
        finally:
            if isValid(dialog):
                dialog.deleteLater()

    def settings_closed(self, port, draft=None):
        draft = self.checked_draft(draft)
        if draft is None:
            return
        self.table.setCurrentCell(next(index for index, (owner, row) in enumerate(self.capture_entries)
                                       if owner is draft and row['input']['port'] == port), 1)
        self.capture_edited()

    def capture_inclusion_changed(self, item):
        if not self.active_captures or item.column() != 0 or not (item.flags() & QtCore.Qt.ItemIsUserCheckable
                                                                 and item.flags() & QtCore.Qt.ItemIsEnabled):
            return
        draft, row = self.capture_entries[item.row()]
        draft.set_included(row['input']['port'], item.checkState() == QtCore.Qt.Checked)
        self.capture_edited()

    def capture_edited(self):
        self.capture_compiled, self.capture_error = False, ''
        if self.active_captures:
            try:
                self.model.capture(several_target_preset(self.active_captures))
                self.capture_compiled = True
            except ValueError as error:
                self.capture_error = str(error)
        self.render()

    def clear_capture(self):
        self.active_captures, self.capture_compiled, self.capture_error = [], False, ''
        self.capture_entries = []
        self.captures, self.graph_path = [], ''
        self.input_display = {}
        self.capture_notes, self.capture_all_notes = [], []
        self.target_list.set_rows([])
        self.default_target_count = 0
        self.show_all_targets.hide()
        self.show_all_targets.setChecked(False)

    def discard_guard(self):
        if not self.model.dirty and (not self.active_captures or self.capture_compiled):
            return True
        name = self.model.selected or self.model.draft['name'].strip()
        if self.model.saved is not None:
            message = 'Leave without saving your changes to “{}”?'.format(name)
        else:
            message = ('Leave without saving “{}”?'.format(name) if name
                       else 'Leave without saving this new preset?')
        # Keep Editing, not Cancel, so the answer cannot be mistaken for the Cancel that may have opened this box.
        # It is the default, as for every unsaved-change prompt: Enter writes nothing.
        choices = ["Don't Save", 'Keep Editing'] + (['Save'] if self.can_save_capture() else [])
        choice = ask(self, 'Unsaved preset', message, choices, default='Keep Editing')
        return self.save() if choice == 'Save' else choice == "Don't Save"

    def name_changed(self, name):
        name = name.rstrip(' ')
        if name != self.model.draft['name']:
            self.model.draft['name'] = name
            self.render()

    def finish_name_edit(self):
        if self.name_edit.text() != self.model.draft['name']:
            self.name_edit.setText(self.model.draft['name'])

    def choose_preset(self, index):
        name = self.preset_combo.itemText(index)
        if not name or name == self.model.selected:
            return
        if self.discard_guard():
            try:
                self.model.select(name)
                self.clear_capture()
                self.presets_changed.emit()
            except (OSError, ValueError) as error:
                self.warn(error)
        self.render()

    def new(self):
        if self.discard_guard():
            self.model.new()
            self.clear_capture()
            self.render()
            self.name_edit.setFocus()

    def cancel_new(self):
        if self.discard_guard():
            name = self.model.previous if self.model.previous in self.model.presets else preferred_preset(self.model.presets)
            try:
                self.model.select(name)
                self.clear_capture()
            except (OSError, ValueError) as error:
                self.warn(error)
            self.render()

    @QtCore.Slot(str)
    def drop_graph(self, name):
        try:
            with self.graph_drop.reading():
                graph, candidates, notes = self.scene_capture.capture(name, target_kind='all', include_drafts=True)
                candidates, notes = self.scene_capture.listed_targets(graph, candidates, notes)
                if not candidates:
                    raise ValueError('No node in this graph has an open input the connector can fill.')
            if self.active_captures or self.model.draft['mappings'] or self.model.draft['sources']:
                if not confirm_mapping_replacement(self, self.model):
                    return
            with busy_cursor():
                self.show_captured_graph(graph, candidates, notes)
        except (RuntimeError, OSError, ValueError) as error:
            self.warn(error)

    def show_captured_graph(self, graph, candidates, notes):
        try:
            self.captured_lifetime = self.read_graph_lifetime(graph) if self.read_graph_lifetime else None
        except (ImportError, RuntimeError, ValueError):
            self.captured_lifetime = None
        # Resolve graph groups and the artist's port order once, while capturing the example.
        drafts = [candidate.get('draft') or candidate.get('capture_draft') for candidate in candidates]
        display_inputs = getattr(self.scene_capture, 'display_inputs', None)
        inputs = display_inputs(graph, [draft for draft in drafts if draft]) if display_inputs else {}
        ranked = []
        for candidate, draft in zip(candidates, drafts):
            group = draft.start_target_selection() if draft else (0 if candidate['preset']['mappings'] else 2)
            ranked.append((group, candidate))
        ranked.sort(key=lambda entry: entry[0])  # Keep graph order within each group.
        candidates = [candidate for _, candidate in ranked]
        self.default_target_count = sum(group < 2 for group, _ in ranked)
        rows = []
        for candidate in candidates:
            alone = len(candidates) > 1 and not joins_targets(candidate)
            tip = graph + ' ' + candidate['compound'] + ('\n' + candidate['description'] if candidate.get('description') else '')
            if alone:
                tip += '\nThis target uses a single-target preset. Selecting it clears the other targets.'
            rows.append((candidate.get('label', target_label(candidate['compound'])),
                         ('on its own · ' if alone else '') + '{} of {} wired'.format(*wired_count(candidate)),
                         tip, alone))
        self.captures, self.graph_path, self.input_display = candidates, graph, inputs
        self.capture_notes, self.capture_all_notes = notes, notes
        ready = [i for i, (group, _) in enumerate(ranked) if group == 0]
        checked = [i for i in ready if not rows[i][3]] or ready[:1]
        self.target_list.set_rows(rows, checked, self.drop_height())
        self.show_all_targets.blockSignals(True)
        self.show_all_targets.setChecked(False)
        self.show_all_targets.blockSignals(False)
        self.show_all_targets.setVisible(self.default_target_count < len(candidates))
        self.targets_changed()
        if notes:
            cmds.warning('Mapping capture notes:\n' + '\n'.join(note['detail'] for note in notes))

    def target_filter_changed(self):
        self.filter_targets()
        self.render()

    def filter_targets(self):
        count = len(self.captures) if self.show_all_targets.isChecked() else self.default_target_count
        self.target_list.show_rows(count)
        visible = bool(self.target_list.titles())
        self.target_list.setVisible(visible)
        self.compound_label.setVisible(visible)

    def choose_targets(self, indexes):
        """Check exactly these rows of the Target list, as the author's clicks would leave them."""
        self.target_list.set_checked(indexes)
        self.targets_changed()

    def targets_changed(self):
        """Capture the checked targets. One keeps its own view; several share the table in list order and become one
        preset."""
        self.filter_targets()
        chosen = [self.captures[index] for index in self.target_list.checked()]
        if len(chosen) > 1:
            self.capture_notes = [note for candidate in chosen for note in candidate.get('capture_notes', ())]
            self.active_captures = [candidate.get('draft') or candidate['capture_draft'] for candidate in chosen]
        else:
            self.capture_notes = chosen[0].get('capture_notes', self.capture_all_notes) if chosen else self.capture_all_notes
            draft = (chosen[0].get('draft') or chosen[0].get('capture_draft')) if chosen else None
            self.active_captures = [draft] if draft is not None else []
        self.capture_compiled, self.capture_error = False, ''
        self.model.capture(chosen[0]['preset'] if len(chosen) == 1 and not self.active_captures else empty_preset())
        if self.active_captures:
            self.capture_edited()
        else:
            self.render()

    def share_saved_example(self):
        if self.graph_path and self.captured_lifetime is not None and self.model.saved and not self.model.dirty:
            chosen = tuple(self.captures[i]['compound'] for i in self.target_list.checked())
            if chosen:
                key = self.graph_path, chosen if len(chosen) > 1 else chosen[0]
                self.example_ready.emit(self.model.saved, key, self.captured_lifetime)

    def save(self):
        if not self.can_save_capture():
            self.warn('Complete and preview the visible mapping before saving.')
            return False
        try:
            path = self.model.save()
        except (OSError, ValueError) as error:
            self.warn(error)
            return False
        self.share_saved_example()
        self.clear_capture()
        self.render()
        self.detail.setText('Saved to {}'.format(path))
        self.detail.show()
        self.presets_changed.emit()
        return True

    def rename(self):
        name, accepted = preset_name_dialog(self, 'Rename Preset', 'Preset name:', self.model.selected)
        if accepted:
            try:
                self.model.rename(name)
                self.render()
                self.presets_changed.emit()
            except (OSError, ValueError) as error:
                self.warn(error)

    def save_as(self):
        if not self.can_save_capture():
            self.warn('Complete and preview the visible mapping before saving.')
            return
        name, accepted = preset_name_dialog(self, 'Save Preset As', 'New preset name:')
        if accepted:
            try:
                if not self.can_save_capture():
                    raise ValueError('The authoring draft changed. Preview the visible mapping before saving.')
                self.model.save_as(name)
                self.clear_capture()
                self.render()
                self.presets_changed.emit()
            except (OSError, ValueError) as error:
                self.warn(error)

    def delete(self):
        message = 'Delete preset {}? Scene connections will remain.'.format(self.model.selected)
        if self.model.dirty:
            message += '\nUnsaved mapping changes will also be discarded.'
        if ask(self, 'Delete Preset', message, ['Delete', 'Cancel']) == 'Delete':
            try:
                self.model.delete()
                self.clear_capture()
                self.render()
                self.presets_changed.emit()
            except (OSError, ValueError) as error:
                self.warn(error)


# =====================================================================================================================
# Make Connections tab: choose objects for a preset's roles and the graphs to connect, then connect, fix,
# unselect or disconnect them.
# =====================================================================================================================

def scene_label(path):
    if isinstance(path, (list, tuple)):
        return ', '.join(scene_label(item) for item in path) if path else 'Empty array'
    # A prim names where it lives, so a USD `cam` and a Maya `cam` read apart: a picked file by
    # its file name, an Outliner stage by its name there.
    usd = usd_address(path)
    if usd:
        return '{} ({})'.format(usd[1].rsplit('/', 1)[-1] or usd[1], os.path.basename(usd[0]))
    stage = usd_stage_address(path)
    if stage:
        parts = [part for part in stage[0].split('|') if part]
        return '{} ({})'.format(stage[1].rsplit('/', 1)[-1] or stage[1], parts[-2] if len(parts) > 1 else parts[-1])
    picked = file_address(path)
    if picked:
        return os.path.basename(picked)
    address = output_address(path)
    return address[1].lstrip('/') + '.' + address[2] if address else path.rsplit('|', 1)[-1]


def source_tooltip(path):
    if isinstance(path, (list, tuple)):
        return '\n'.join(source_tooltip(item) for item in path)
    usd = usd_address(path)
    if usd:
        return usd[0] + ' ' + usd[1]
    stage = usd_stage_address(path)
    if stage:
        return proxy_label(stage[0]) + ' (Outliner stage) ' + stage[1]
    picked = file_address(path)
    if picked:
        return picked
    address = output_address(path)
    return address[0] + ' ' + address[1] + '.' + address[2] if address else path or ''


def graph_label(path):
    return scene_label(path.rsplit('|', 1)[0]) if '|' in path[1:] else scene_label(path)


TARGET_LIST_PADDING = 8  # Around Bifrost Graphs' rows; the bottom gives way rather than scroll a sliver.
CONNECT_BUTTON_MAX_WIDTH = 400  # About 30 pixels past three short names and a graph.


def connect_label(metrics, names, graph, width=None):
    """`Connect <names> to <graph>` within width: names drop from the end behind an ellipsis, then the text elides in
    its middle. With no metrics, the full text."""
    def text(count):
        return 'Connect {} to {}'.format(', '.join(names[:count] + (['…'] if count < len(names) else [])), graph)

    if metrics is None or metrics.horizontalAdvance(text(len(names))) <= width:
        return text(len(names))
    for count in range(len(names) - 1, 0, -1):
        if metrics.horizontalAdvance(text(count)) <= width:
            return text(count)
    return metrics.elidedText(text(1), QtCore.Qt.ElideMiddle, width)


class ObjectNames(ElidedLabel):
    """Connection names stay on one elided line within the allocated cell width."""

    def __init__(self, paths, parent=None):
        super(ObjectNames, self).__init__(', '.join(scene_label(path) for path in paths) or 'None', parent)
        self.setToolTip(source_tooltip(paths))
        self.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Expanding)


class MakeConnections(QtWidgets.QWidget):
    preset_selected = QtCore.Signal(str)
    edit_mapping_requested = QtCore.Signal(str)

    def __init__(self, parent=None, store=None, scene=None):
        super(MakeConnections, self).__init__(parent)
        self._selection_epoch = 0
        self.store = store or PresetStore(maya_preset_directory(),
                                          validator=validate_editor_preset)
        self.scene = scene or ConnectionScene()
        self.presets, self.preset, self.selected_name = {}, None, None
        self.source_choices, self.known_targets, self.checked = {}, set(), {}
        self.source_identities = {}
        self.explicit_sources = set()
        self.authored_example = None
        self.confirmed_example_sources = None
        self.pending_example_roles = set()
        self.usd_files = []  # Files browsed in this window are available across compatible selectors.
        self.geometry_files = []  # Alembic, BOB and VDB files chosen with File…, a sequence by its #### name.
        self.path_files = []  # Any file chosen with File… for a string input, whose path the input takes.
        self.view, self.feedback = {'sources': {}, 'targets': [], 'errors': []}, ''
        self.pickers, self.available, self.connected = {}, [], []
        # A preset with several targets lists one row per graph; each graph keeps the assignment its pick chose.
        self.assignment_choice, self.assignment_options = {}, {}
        self.confirmed_local_assignments = []
        style_connector_panel(self)
        self.layout_pixels = connector_layout_pixels(self)
        px = self.layout_pixels
        self.action_height = main_action_height(self)
        layout = QtWidgets.QVBoxLayout(self)
        layout.setContentsMargins(12, px(16), 12, px(11))
        layout.setSpacing(0)
        header = QtWidgets.QHBoxLayout()
        header.setSpacing(6)
        label = ui_label('Mapping Preset:', self)
        label.setMinimumWidth(px(93))
        self.preset_combo = PresetComboBox()
        self.preset_combo.setMinimumHeight(self.action_height)
        header.addWidget(label)
        header.addWidget(self.preset_combo, 1)
        layout.addLayout(header)
        layout.addSpacing(px(14))
        self.setup = QtWidgets.QWidget()
        setup = QtWidgets.QGridLayout(self.setup)
        setup.setContentsMargins(0, 0, 0, 0)
        setup.setHorizontalSpacing(12)
        setup.setVerticalSpacing(px(5))
        setup.setColumnStretch(0, 1)
        setup.setColumnStretch(1, 1)
        self.sources_label = ui_label('Object', self)
        setup.addWidget(self.sources_label, 0, 0)
        self.targets_label = ui_label('Bifrost Graphs and Compounds', self)
        setup.addWidget(self.targets_label, 0, 1)
        self.sources_area = QtWidgets.QWidget()
        self.sources_layout = QtWidgets.QVBoxLayout(self.sources_area)
        # Preserve each card's padding when a hidden multi-object setup reappears.
        self.sources_layout.setSizeConstraint(QtWidgets.QLayout.SetMinimumSize)
        self.sources_layout.setContentsMargins(0, 0, 0, 0)
        self.sources_layout.setSpacing(12)
        setup.addWidget(self.sources_area, 1, 0, QtCore.Qt.AlignTop)
        self.targets_list = QtWidgets.QScrollArea()
        self.targets_list.setWidgetResizable(True)
        self.targets_list.setHorizontalScrollBarPolicy(QtCore.Qt.ScrollBarAlwaysOff)
        self.targets_list.setStyleSheet('QScrollArea { background: #1f1f1f; border: none; }')
        self.targets_content = QtWidgets.QWidget()
        self.targets_content.setObjectName('bifrostTargets')
        self.targets_content.setStyleSheet('QWidget#bifrostTargets { background: #1f1f1f; }')
        self.targets_layout = QtWidgets.QVBoxLayout(self.targets_content)
        self.targets_layout.setContentsMargins(*[TARGET_LIST_PADDING] * 4)
        self.targets_layout.setSpacing(6)
        self.targets_layout.setAlignment(QtCore.Qt.AlignTop)
        self.targets_list.setWidget(self.targets_content)
        self.target_buttons = {}
        setup.addWidget(self.targets_list, 1, 1, QtCore.Qt.AlignTop)
        self.connect_button = QtWidgets.QPushButton('Connect Objects to Graph')
        self.connect_button.setProperty('mainAction', True)
        self.connect_button.setProperty('accent', True)
        self.connect_button.setMinimumHeight(self.action_height)
        self.connect_button.setStyleSheet('QPushButton { padding: 0px %dpx; }' % px(ACTION_BUTTON_SIDE_PADDING))
        self.connect_button.setMaximumWidth(px(CONNECT_BUTTON_MAX_WIDTH))
        setup.setRowMinimumHeight(2, px(18))
        setup.addWidget(self.connect_button, 3, 0, 1, 2, QtCore.Qt.AlignHCenter)
        layout.addWidget(self.setup)
        self.help_gap = QtWidgets.QSpacerItem(0, px(16), QtWidgets.QSizePolicy.Minimum, QtWidgets.QSizePolicy.Fixed)
        layout.addItem(self.help_gap)
        self.help_block = QtWidgets.QWidget()
        help_layout = QtWidgets.QVBoxLayout(self.help_block)
        help_layout.setSizeConstraint(QtWidgets.QLayout.SetMinimumSize)
        help_layout.setContentsMargins(0, 0, 0, 0)
        help_layout.setSpacing(px(16))
        self.help = QtWidgets.QLabel()
        self.object_help = QtWidgets.QLabel()
        for label in (self.help, self.object_help):
            label.setWordWrap(True)
            label.setTextFormat(QtCore.Qt.PlainText)
            label.setAlignment(QtCore.Qt.AlignCenter)
            help_layout.addWidget(label)
        layout.addWidget(self.help_block)
        layout.addSpacing(px(18))
        divider = QtWidgets.QFrame()
        divider.setFrameShape(QtWidgets.QFrame.HLine)
        divider.setFrameShadow(QtWidgets.QFrame.Plain)
        divider.setStyleSheet('color: #202020;')
        layout.addWidget(divider)
        layout.addSpacing(px(15))
        self.heading = ui_label('Connections', self)
        layout.addWidget(self.heading)
        layout.addSpacing(px(5))
        self.table = QtWidgets.QTableWidget(0, 5)
        self.table.setHorizontalHeaderLabels(['Object Type', 'Objects', self.graph_titles()[1], 'Connection Status', ''])
        self.table.setSelectionMode(QtWidgets.QAbstractItemView.NoSelection)
        self.table.setEditTriggers(QtWidgets.QAbstractItemView.NoEditTriggers)
        self.table.setFocusPolicy(QtCore.Qt.NoFocus)
        self.table.setShowGrid(False)
        self.table.setFrameShape(QtWidgets.QFrame.NoFrame)
        self.table.setAlternatingRowColors(True)
        self.table.setFont(adjusted_font(self, -1))
        text_inset = self.table.style().pixelMetric(QtWidgets.QStyle.PM_FocusFrameHMargin, None, self.table) + 1
        inset = max(4, text_inset)
        self.table.setStyleSheet('QTableWidget { background: #1f1f1f; alternate-background-color: #262626; color: #b7b7b7; } '
                                'QTableWidget::item { border: none; padding: 0px ' + str(inset - text_inset) + 'px 0px '
                                + str(inset - text_inset + TABLE_EDGE) + 'px; } '
                                'QHeaderView::section { border: none; padding: 4px ' + str(inset) + 'px 4px '
                                + str(inset + TABLE_EDGE) + 'px; background: #313131; color: #b7b7b7; }')
        self.table.verticalHeader().hide()
        self.table.verticalHeader().setDefaultSectionSize(max(px(42), 2 * self.table.fontMetrics().height() + 8))
        head = self.table.horizontalHeader()
        head.setFont(self.font())
        head.setDefaultAlignment(QtCore.Qt.AlignLeft | QtCore.Qt.AlignVCenter)
        head.setFixedHeight(max(px(29), self.fontMetrics().height() + 8))
        head.setSectionResizeMode(QtWidgets.QHeaderView.Interactive)
        measure = QtWidgets.QPushButton('Select…', self.table)
        measure.hide()
        measure.setFont(self.table.font())
        measure.ensurePolished()
        self.select_button_width = max(px(49), measure.sizeHint().width())
        self.object_column_extra = self.select_button_width + px(8)
        measure.deleteLater()
        metrics = self.table.fontMetrics()  # Disconnect keeps Fix's side padding.
        self.disconnect_button_width = (px(FIX_BUTTON_WIDTH) + metrics.horizontalAdvance('Disconnect')
                                        - metrics.horizontalAdvance('Fix'))
        # Item padding places cell widgets too: TABLE_EDGE more on every cell's left, and the Disconnect cell keeps
        # TABLE_EDGE more on its right, with room for its button between.
        for column, width in enumerate((px(110), px(220) + self.object_column_extra, px(190), px(140), self.disconnect_button_width + 8
                                        + 2 * (inset - text_inset) + 2 * TABLE_EDGE)):
            self.table.setColumnWidth(column, max(width, head.sectionSizeHint(column)))
        head.setSectionResizeMode(1, QtWidgets.QHeaderView.Stretch)  # Objects takes the spare width.
        head.setSectionResizeMode(4, QtWidgets.QHeaderView.Fixed)
        self.table.setMinimumHeight(180)
        layout.addWidget(self.table, 1)
        layout.addSpacing(px(16))
        footer = QtWidgets.QHBoxLayout()
        footer.addStretch()
        self.refresh_button = QtWidgets.QPushButton('Refresh')
        self.refresh_button.setProperty('mainAction', True)
        self.refresh_button.setMinimumSize(px(75), self.action_height)
        footer.addWidget(self.refresh_button)
        layout.addLayout(footer)
        self.preset_combo.activated.connect(self.choose_preset)
        self.connect_button.clicked.connect(self.connect_selected)
        self.refresh_button.clicked.connect(self.refresh)

    def hideEvent(self, event):
        self._selection_epoch += 1
        super().hideEvent(event)

    def closeEvent(self, event):
        self._selection_epoch += 1
        super().closeEvent(event)

    def set_presets(self, presets, selected=None, *, scan=True):
        """Without `scan`, a hidden tab only takes the presets; a changed preset clears its rows until it shows again."""
        accepted = {name: validate_editor_preset(data) for name, data in presets.items()}
        if any(name != data['name'] for name, data in accepted.items()):
            raise ValueError('Preset name must match its store key.')
        presets = accepted
        # An unavailable explicit choice must not fall back while its draft survives.
        name = selected if selected is not None else self.selected_name if self.selected_name in presets else preferred_preset(presets)
        changed = name != self.selected_name or self.preset != presets.get(name)
        self.presets, self.selected_name = deepcopy(presets), name
        self.preset = self.presets.get(name)
        if self.authored_example and self.authored_example[0] != self.preset:
            self.authored_example = None
        if changed:
            self.source_choices, self.known_targets, self.checked = {}, set(), {}
            self.assignment_choice = {}
            self.confirmed_local_assignments = []
            self.confirmed_example_sources = None
            self.source_identities.clear()
            self.explicit_sources.clear()
            self.connected = []
        self.preset_combo.blockSignals(True)
        self.preset_combo.clear()
        self.preset_combo.addItems(sorted(self.presets))
        self.preset_combo.setCurrentIndex(self.preset_combo.findText(name or ''))
        self.preset_combo.setEnabled(bool(self.presets))
        self.preset_combo.blockSignals(False)
        if scan:
            self.refresh_scene()
        elif changed:
            self.view = {'sources': {}, 'targets': [], 'errors': []}
            self.render()

    def choose_preset(self, index):
        name = self.preset_combo.itemText(index)
        if name and name != self.selected_name:
            self.preset_selected.emit(name)

    def refresh(self):
        presets, errors = load_editor_presets(self.store)
        self.feedback = '\n'.join(errors)
        self.set_presets(presets, self.selected_name)

    def refresh_scene(self):
        self.scan_scene()
        if isValid(self):
            self.render()

    def scan_scene(self):
        if not isValid(self): return
        try:
            self.view = self.scene.scan(self.preset, self.known_targets)
        except (RuntimeError, OSError, ValueError) as error:
            self.view = {'sources': {}, 'targets': [], 'errors': [str(error)]}
        if not isValid(self): return
        keys = {target['key'] for target in self.view['targets']}
        if self.authored_example and self.authored_example[0] == self.preset and self.authored_example[1] not in keys:
            self.authored_example = None
        self.known_targets.intersection_update(keys)
        lost = {key[0] for key, checked in self.checked.items() if checked and isinstance(key[1], tuple) and key not in keys}
        self.checked = {key: value for key, value in self.checked.items() if key in keys}
        for key in keys:
            if key[0] in lost:
                self.checked[key] = False  # A substitute needs a fresh click before using pending sources.

    def needs_target_choice(self, target):
        graph = target['key'][0]
        return len(self.assignment_options.get(graph, ())) > 1 and graph not in self.assignment_choice

    def selected_targets(self):
        return [target for target in self.available if self.checked.get(target['key']) and not self.needs_target_choice(target)]

    def unconfirmed_example_roles(self, target, roles):
        """A freshly captured Maya fallback or an entirely unwired optional target needs an explicit Connect."""
        confirmed = self.confirmed_example_sources
        accepted = confirmed[1] if confirmed and confirmed[0] == self.authored_example else {}
        by_id = {role['id']: role for role in roles}
        pending = set()
        for part in target.get('parts', [target]):
            states = part['roles']
            routes = part.get('usd', {})
            unwired = (all(state['status'] == 'Disconnected' for state in states.values())
                       and not any(route.get('stage_feed') or route.get('prim')
                                   or route.get('prim_feed', {}).get('kind') == 'node'
                                   or route.get('prim_feed', {}).get('maya') for route in routes.values()))
            for key, route in routes.items():
                if route.get('stage_feed') or route.get('prim'):
                    continue
                state, role = states[key], by_id[key]
                fallback = (role.get('nodes', {}).get('shape') == 'camera' and usd_object_type(role) == 'Camera'
                            and state['status'] == 'Connected' and state['source'] is not None)
                if not (fallback or unwired and state.get('stage_default')):
                    continue
                if key in accepted:
                    try:
                        identity = self.scene.source_identity(self.preset, role, state['source']) if fallback else None
                        if identity == accepted[key]:
                            continue
                    except (OSError, RuntimeError, ValueError):
                        pass  # A changed Maya object needs a fresh choice.
                pending.add((target['key'], key))
        return pending

    def observed_source_choice(self, target, role):
        """A safe pending choice. Leave the actual connection state and its Fix source untouched."""
        state = target['roles'][role['id']]
        if (target['error'] or not target['writable'] or state.get('source_conflict')
                or (target['key'], role['id']) in self.pending_example_roles):
            return None
        if state['status'] == 'Connected':
            return state['source']
        route = target.get('usd', {}).get(role['id'])
        if (route and route.get('prim') and 'stage_feed' in route and not route['stage_feed'] and not route.get('prim_note')
                and not route.get('stage_note') and state['status'] == 'Partial'
                and route['prim_feed']['kind'] in ('input', 'literal') and not route['prim_feed'].get('maya')):
            filename = self.scene.matching_saved_prim(target['key'][0], route['prim'], usd_object_type(role))
            if filename:
                return usd_choice(filename, route['prim'])
        return None

    def prefill_sources(self, roles):
        targets = self.selected_targets()
        destinations = [(graph_label(t['key'][0]), t['key'][1]) for t in targets]
        if not destinations and self.preset:
            if 'targets' in self.preset:
                compound = tuple('/' + recorded_target_label(t) for t in self.preset['targets'])
            else:
                compound = '/' if preset_target_kind(self.preset) == 'graph' else '/' + recorded_target_label(
                    self.preset['target'], 'mapped target')
            destinations = [('Preset inputs', compound)]
        headings = {}
        bases = [re.sub(r' \(\d+\)$', '', role['label']) for role in roles]
        for role, base in zip(roles, bases):
            key = role['id']
            tips, receivers = [], {}
            for name, compound in destinations:
                tips.append(name)
                for receiver, _, ports in role_destination_groups(self.preset, compound, role):
                    receivers[receiver] = None
                    tips.extend(ports)
            self.pickers[key].parentWidget().setToolTip('\n'.join(tips))
            if bases.count(base) == 1:
                base = role['label']
            headings.setdefault((base, tuple(receivers)), []).append(key)
            if key not in self.explicit_sources:
                bindings = [self.observed_source_choice(t, role) for t in targets]
                choice = bindings[0] if bindings and all(v == bindings[0] for v in bindings) else None
                if choice is not None:
                    try:
                        self.source_identities[key] = self.scene.source_identity(self.preset, role, choice)
                    except (OSError, RuntimeError, ValueError):
                        choice = None
                if choice is None:
                    self.source_identities.pop(key, None)
                self.source_choices[key] = deepcopy(choice)
            choice = self.source_choices.get(key)
            optional = role.get('usd', {}).get('optional')
            stage = targets and all(t.get('usd', {}).get(key, {}).get('stage') for t in targets)
            prompt = empty_override_label(stage) if optional else 'Select ' + role['label'] + '…'
            self.pickers[key].setText(scene_label(choice) if choice is not None else prompt)
            self.pickers[key].setToolTip(source_tooltip(choice) or ('Leave empty to use the stage default.' if optional
                                         else 'Choose ' + role['label'] + ' for the checked graphs.'))
        for (base, receivers), keys in headings.items():
            destination = ' for ' + ', '.join(receivers) if receivers else ''
            for index, key in enumerate(keys, 1):
                ordinal = ' ({})'.format(index) if len(keys) > 1 else ''
                heading = self.source_headings[key]
                heading.setText(base + ordinal + destination)
                heading.setToolTip(heading.text() + '\n' + self.pickers[key].parentWidget().toolTip())

    def check_target(self, key, checked):
        button = self.target_buttons.get(key)
        if button is None or not button.isEnabled():
            return
        self.checked[key] = checked
        if checked:
            self.known_targets.add(key)
        self.feedback = ''
        self.prefill_sources(self.display_roles())
        self.update_help()

    @busy_cursor()
    def source_changed(self, role_id, path, identity, after_close=None):
        self.explicit_sources.add(role_id)
        self.source_choices[role_id] = path
        if path is None:
            self.source_identities.pop(role_id, None)
        else:
            self.source_identities[role_id] = identity
        self.feedback = ''
        if self.preset and any(role['id'] == role_id and role.get('usd', {}).get('optional')
                               for role in self.preset['sources']):
            if after_close is None:
                self.render()
            else:
                after_close.append(self.render)
        else:
            self.pickers[role_id].setText(scene_label(path))
            self.pickers[role_id].setToolTip(source_tooltip(path))
            self.update_help()

    def select_source(self, role, target=None):
        # Open Select… for one role: list compatible Maya, USD and file sources, then connect, fix or reload on confirm.
        if not isValid(self): return False
        preset = deepcopy(self.preset); check_owner = _selection_owner_guard(self)
        keys = {item['key'] for item in self.selected_targets()}
        def check_choice():
            check_owner()
            if (self.preset != preset or target is None
                    and {item['key'] for item in self.selected_targets()} != keys):
                raise ValueError('The mapping changed or different targets were selected. Close this selector and choose again.')
        multiple, takes_usd = collection_role(role), takes_usd_object(role)
        camera_options = target is not None and self.camera_options_available(role)
        camera_draft = {}
        mesh_slot = maps_mesh_slot(preset, role)
        takes_files = bool(file_readers_for(role, preset))
        takes_prims = not mesh_slot and takes_geometry_sources(role) and 'mesh' in geometry_families(role)
        takes_paths = path_role(preset, role)
        selected = target['roles'][role['id']]['source'] if target else self.source_choices.get(role['id'])
        elements = role.get('element_layout')
        if multiple and selected is None and target is None:
            bindings = [item['roles'][role['id']]['source'] for item in self.available if item['key'] in keys]
            if bindings and all(value == bindings[0] for value in bindings):
                selected = bindings[0]
        managed_camera = camera_options
        def reader_binding():
            if target is None or not usd_address(selected):
                return None
            found = self.scene.ordinary_reload_binding(preset, target, role)
            if managed_camera and found and found['file_input'] is not None:
                return None  # The camera reload preserves authored filename drivers.
            return found

        observed_file, opening_error, invalidated = None, '', False
        choice_hint = ''
        try:
            with busy_cursor():
                if target is not None:
                    # A picker reflects the graph at opening. Preflight protects later edits during selection.
                    current_target = self.scene._scan_target_rows(preset, [target]).get(target['key'])
                    if (current_target is None or current_target['graph_uuid'] != target['graph_uuid']
                            or current_target.get('graph_lifetime') != target.get('graph_lifetime')
                            or [part.get('identity') for part in planned_parts([target])]
                            != [part.get('identity') for part in planned_parts([current_target])]):
                        invalidated = True
                        raise ValueError('The mapped target was removed or replaced. Choose the target again.')
                    if current_target != target:
                        target, invalidated = current_target, True
                        selected = target['roles'][role['id']]['source']
                    blocked = target['error'] or target['roles'][role['id']].get('stage_note')
                    if blocked or not target['writable']:
                        raise ValueError(blocked or 'The target graph is locked or referenced.')
                binding = reader_binding()
                if target and not elements and ('usd' in role or usd_attribute_role(role) or takes_geometry_sources(role)):
                    state = target['roles'][role['id']]
                    objects = state['objects']
                    pick = usd_address(objects[0]) if len(objects) == 1 else None
                    if pick:
                        observed_file = pick[0]
                        opening_error = state.get('error', '')
                choices, maya_inventory, choice_hint = self.maya_source_inventory(preset, role, target, multiple)
                check_choice()
        except (RuntimeError, ValueError) as error:
            try: check_owner()
            except ValueError: return False
            if invalidated:
                self.refresh_scene()
            ask(self, 'Select Source', str(error), ['OK'], warning=True)
            return
        if elements:
            for source in selected or ():
                address = usd_address(source)
                if address and address[0] not in self.usd_files:
                    self.usd_files.append(address[0])
        empty_allowed = multiple and preset_target_kind(preset) != 'graph' and not geometry_role(role)
        current = usd_pick(selected) if takes_usd or takes_prims else None
        followed_proxy = current['proxy'] if current else None
        shared = shared_usd_roles(preset, role)
        if not followed_proxy and len(shared) > 1:
            # Prim overrides can share a Stage wire that already follows a Maya proxy.
            stage = target.get('usd', {}).get(role['id'], {}).get('stage') if target else None
            if stage:
                followed_proxy = stage.get('proxy')
            elif target is None:
                peers = {pick[0] for peer in shared if (pick := usd_stage_address(self.source_choices.get(peer['id'])))}
                if len(peers) == 1:
                    followed_proxy = peers.pop()
        picked_file = file_address(selected) if takes_files or takes_paths else None
        optional = role.get('usd', {}).get('optional', False)
        stage_default = None
        limits, allowed_stage = {}, None
        if optional:
            limits = override_stage_limits(shared, role, [target] if target else self.selected_targets(),
                                          None if target else self.source_choices)
            if len(limits) == 1:
                allowed_stage = next(iter(limits))
            if allowed_stage:
                binding_kind, address = allowed_stage.split(':', 1)
                followed_proxy = address if binding_kind == 'outliner' else None
                if binding_kind == 'file' and address not in self.usd_files:
                    self.usd_files.append(address)
            stage_default = (target['roles'][role['id']].get('stage_default', False) if target else selected is None)
            stage = target.get('usd', {}).get(role['id'], {}).get('stage') if target else None
            if stage and stage['kind'] == 'file' and stage['file'] not in self.usd_files:
                self.usd_files.append(stage['file'])
            sources = [target['roles'][other['id']]['source'] if target else self.source_choices.get(other['id'])
                       for other in shared if other['id'] != role['id']]
            for path in sources:
                known_file = usd_address(path)
                if known_file and known_file[0] not in self.usd_files:
                    self.usd_files.append(known_file[0])
        if current and current['kind'] == 'file' and current['file'] not in self.usd_files:
            self.usd_files.append(current['file'])
        elif observed_file and observed_file not in self.usd_files:
            self.usd_files.append(observed_file)  # A newly incompatible prim can still be repaired in its file.
        picked_files = self.path_files if takes_paths else self.geometry_files
        if picked_file and picked_file not in picked_files:
            picked_files.append(picked_file)
        paths = ([selected] if current or picked_file else (selected or []) if multiple else
                 [selected] if selected in choices else [])
        suggested = self.observed_source_choice(target, role) if target and selected is None and takes_usd else None
        if suggested and usd_address(suggested):
            filename, _ = usd_address(suggested)
            if filename not in self.usd_files:
                self.usd_files.append(filename)
            paths = [suggested]
        opening, added = True, None
        added_usd_file, selected_filename, selector_placement = None, None, None
        selection_prompt = ''
        kind = role['label'] if value_role(role) or 'nodes' not in role else readable_name(
            role['nodes'].get('shape') or role['nodes']['transform'])
        if optional:
            kind = readable_name(usd_object_type(role)) or 'USD Prim'
        plural = kind if multiple else plural_object_label(kind)
        hint = ('' if target is not None else
                'Use selection confirms these values for Connect; an empty selection supplies an empty array.' if empty_allowed else
                'Use selection confirms these values for Connect.' if multiple else
                'Use selection chooses this object for Connect.')
        if role.get('contribution') == 'array':
            hint += (' Choose one whole-array output, or remove every selected row to supply an empty array.' if empty_allowed else
                     ' Choose one whole-array output; its array may be empty.')
        if optional:
            hint = 'Use the stage default, or choose a prim from a saved USD file.'
            if limits:
                users = ', '.join(dict.fromkeys(user for group in limits.values() for user in group))
                if allowed_stage:
                    kind_key, address = allowed_stage.split(':', 1)
                    owner = os.path.basename(address) if kind_key == 'file' else 'Outliner stage ' + proxy_label(address)
                    hint = 'This override shares {} with {}. Choose a prim from {} or use Stage default.'.format(
                        role['usd']['stage'], users, owner)
                else:
                    hint = '{} shares {} with this override. Use Stage default or choose a common USD Stage first.'.format(
                        users, role['usd']['stage'])
                resolution_roles = [r for r in preset['sources'] if render_settings_role(r)]
                if usd_object_type(role) == 'RenderSettings' and resolution_roles:
                    if target is not None and len(resolution_roles) == 1:
                        destination, _ = role_destinations(preset, target['key'][1], resolution_roles[0])
                        hint += ' For resolution from a different file, use Select… on the resolution row for {}.'.format(destination)
                    else:
                        hint += ' For resolution from a different file, use the separate Render Settings source.'
        elif takes_paths:
            hint += (' Choose a Maya object, a prim from a saved USD file, or a file whose path this input '
                     'takes. File… adds a file, and a USD file also lists its prims.' if takes_usd else
                     ' Choose a Maya object, or a file whose path this input takes. File… adds a file.')
        elif usd_attribute_role(role):
            hint += ' Choose a saved USD prim with the {} attribute {}.'.format(role['usd_type'], role['property'])
        elif takes_usd and role.get('usd', {}).get('file_only'):
            hint += (' Choose a camera from a saved USD file.' if usd_object_role(role) else
                     ' Choose a Maya object or a camera from a saved USD file.')
        elif takes_usd:
            hint += (' Choose a prim from a saved USD file.' if usd_object_role(role) else
                     ' Choose a Maya object, or a prim from a saved USD file.')
            if multiple:
                hint += ' A collection takes one prim, not several.'
        elif file_role(role):
            spec = FILE_READERS[role['reader']]
            hint += ' Choose {} {} file ({}). File… adds one.'.format(
                'an' if spec['label'][0] in 'AEIOU' else 'a', spec['label'], spec['extension'])
        elif elements and takes_prims:
            hint += ' Add Maya meshes or Mesh prims from saved USD files in the order the input should receive them.'
        elif takes_files:
            hint += (' Choose a Maya object, a USD mesh prim or an Alembic or BOB file. File… adds a USD, Alembic or BOB file.'
                     if takes_prims else ' Choose a Maya curve or an Alembic or BOB file. File… adds an Alembic or BOB file.')
            hint += ' A collection takes one prim or file, not several.' if multiple else ''
        extensions = ([spec['extension'] for kind, spec in FILE_READERS.items() if kind in file_readers_for(role, preset)]
                      + (list(USD_FILE_EXTENSIONS) if takes_usd or takes_prims else []))
        def no_prim_message(filename):
            if usd_attribute_role(role):
                wanted = 'prim with {} ({})'.format(role['property'], role['usd_type'])
            else:
                schema = usd_object_type(role) if takes_usd else 'Mesh'
                wanted = ' '.join(filter(None, ('compatible', schema, 'prim')))
            message = '{} contains no {}. Choose another USD file.'.format(os.path.basename(filename), wanted)
            note = self.scene.saved_usd_edits_note([filename], role)
            return ' '.join(filter(None, (message, note)))

        def browse_file(parent):
            nonlocal selected_filename, selector_placement
            try:
                check_choice()
                # Record the visible picker before the native file panel can change its screen or position.
                placement = parent.screen(), parent.pos(), parent.size()
                recent = (self.path_files if takes_paths else self.usd_files + self.geometry_files)[-1:] or ['']
                filename, _ = QtWidgets.QFileDialog.getOpenFileName(
                    parent, 'Select USD File' if takes_usd and not takes_paths else 'Select File', recent[0],
                    'All Files (*)' if takes_paths else 'Files ({})'.format(' '.join('*' + extension for extension in extensions)))
                check_choice()
                if not isValid(parent) or parent.choice_closed:
                    return False
                if filename and not takes_paths and filename.lower().endswith(USD_FILE_EXTENSIONS):
                    if not (takes_usd or takes_prims):
                        parent.show_feedback('This input cannot use a USD prim. Choose another file.', failed=True)
                        return False
                    try:
                        with busy_cursor():
                            match = next(self.compatible_usd_prims(preset, role, filename), None)
                    except (OSError, RuntimeError, ValueError) as error:
                        parent.show_feedback('Could not read {}. {}'.format(os.path.basename(filename), error), failed=True)
                        return False
                    if match is None:
                        parent.show_feedback(no_prim_message(filename), failed=True)
                        return False
                selected_filename = filename or None
                if filename:
                    selector_placement = placement
                return bool(filename)
            except (RuntimeError, ValueError):
                if isValid(parent): parent.reject()
                return False
        while True:
            first_open = opening
            folders = {}
            with busy_cursor():
                if takes_usd:
                    stages, stage_tips, usd_inventory = self.usd_inventory(role)
                    if limits:
                        stages = {k: label for k, label in stages.items() if k == allowed_stage}
                        usd_inventory = [item for item in usd_inventory if item['stage'] == allowed_stage]
                elif takes_files or takes_prims:
                    stages, stage_tips, folders, usd_inventory = self.geometry_inventory(preset, role, takes_prims)
                else:
                    stages, stage_tips, usd_inventory = {}, {}, []
                if role.get('usd'):
                    self.note_open_usd_files(usd_inventory, role, [target] if target else self.selected_targets())
                elif (takes_prims and not takes_usd) or (takes_usd and usd_files_only(preset, role)):
                    self.note_open_usd_files(usd_inventory)
                if takes_paths:
                    folders, path_inventory = self.path_inventory()
                    usd_inventory = usd_inventory + path_inventory
            inventory = maya_inventory + usd_inventory
            from_outliner = False
            if opening:  # The selector opens on what the artist has selected in the scene, when it lists that.
                opening = False
                picks = [] if optional else self.scene.scene_picks([item['id'] for item in inventory if item.get('available', True)])
                keep_binding = (suggested or (selected is not None and target is None and role['id'] not in self.explicit_sources)
                                or (selected and camera_options) or (current and current['kind'] == 'stage'))
                if picks and not keep_binding and not (multiple and selected is not None):
                    paths = picks if multiple else picks[:1]
                    from_outliner = True
            if added is not None:  # A file just added with File… replaces the pending choice when it can feed the input.
                if any(item['id'] == added and item.get('available', True) for item in inventory):
                    paths = [added]
                added = None
            focus_source = focus_stage = None
            browse_warning = ''
            browsed_usd = added_usd_file
            if added_usd_file is not None:
                followed_proxy = None
                focus_stage = 'file:' + added_usd_file
                candidates = [item for item in usd_inventory if item.get('available', True)
                              and item['stage'] == 'file:' + added_usd_file]
                filename_label = os.path.basename(added_usd_file)
                if len(paths) == 1 and not multiple:
                    # Browsing the backing file explicitly pins an existing proxy pick for the same prim.
                    old = next((item for item in usd_inventory if item['id'] == paths[0]), None)
                    if old and old.get('usd_file') and usd_file_key(old['usd_file']) == usd_file_key(added_usd_file):
                        pinned = usd_choice(added_usd_file, old['path'])
                        if any(item['id'] == pinned for item in candidates):
                            paths = [pinned]
                if not candidates:  # The file can change after leaving the browser.
                    browse_warning = no_prim_message(added_usd_file)
                elif elements:
                    if len(candidates) == 1:
                        mesh = candidates[0]
                        focus_source = mesh['id']
                        selection_prompt = 'Drag {} from {} into Selected to add it.'.format(mesh['path'], filename_label)
                    else:
                        selection_prompt = '{} compatible Mesh prims in {}. Drag the ones you want into Selected.'.format(
                            len(candidates), filename_label)
                elif not multiple and (optional or render_settings_role(role) or role.get('usd', {}).get('file_only')):
                    paths = [item['id'] for item in candidates] if len(candidates) == 1 else []
                    if optional:
                        stage_default = False  # Keep the default available as an explicit choice after browsing.
                    subject = 'a camera' if usd_object_type(role) == 'Camera' else 'a compatible prim'
                    selection_prompt = '' if paths else 'Select {} from {} above.'.format(subject, filename_label)
                added_usd_file = None
            known = {item['id'] for item in inventory}
            for path in paths if elements else ():
                address = usd_address(path)
                if address and path not in known:
                    stages.setdefault('file:' + address[0], os.path.basename(address[0]))
                    inventory.append(dict(id=path, provider='usd', stage='file:' + address[0], path=address[1],
                                          available=False, description='This saved Mesh prim is unavailable.'))
                    known.add(path)
            contributions = [{'id': 'current_{}'.format(index), 'source': path} for index, path in enumerate(paths)
                             if path in known]
            selection = SourceSelection(inventory, () if from_outliner else contributions, stages=stages,
                                        stage_tips=stage_tips, folders=folders, multiple=multiple, minimum=0 if empty_allowed else 1,
                                        usd_heading='USD files' if elements else 'USD', followed_proxy=followed_proxy)
            if from_outliner:
                # The scene selection locates a visible leaf. Use the same binding as clicking it.
                picks = [selection.source_at_leaf(entry['source']) for entry in contributions]
                if current and selected in known and len(picks) == 1 and selection.tree_key(picks[0]) == selection.tree_key(selected):
                    picks = [selected]  # Preserve the exact bound path when two filenames resolve to this leaf.
                selection.add_sources(picks)

            def unsaved_note(sources, initial):
                files = set()
                blocker = outliner_edits_blocking_selection(sources, self.scene)
                for source in sources:
                    pick = usd_pick(source)
                    if pick and pick['file']:
                        files.add(pick['file'])
                    else:
                        filename = file_address(source)
                        if filename and filename.lower().endswith(USD_FILE_EXTENSIONS):
                            files.add(filename)
                if initial and browsed_usd:
                    files.add(browsed_usd)
                advisory = self.scene.saved_usd_edits_note(sorted(files), role)
                return '\n'.join(filter(None, (blocker, advisory))), blocker

            def check_selection():
                dialog.check_confirmation()
                check_choice()

            def reread(check_intent, on_open=False):
                nonlocal target, invalidated
                check_intent()
                invalidated = True  # Refresh the main rows when this selector closes, including after Cancel.
                with busy_cursor():
                    if managed_camera:
                        request = self.scene.reload_usd_camera(preset, target, role['id'], check_intent=check_intent,
                                                              **({'opening_binding': binding} if on_open else {}))
                    else:
                        request = self.scene.reload_usd_reader(preset, target, role, binding, check_intent=check_intent, on_open=on_open)
                # Carry verified mesh warnings and time rates forward for another click or Use selection.
                target = deepcopy(request.get('target', target))
                adapters = {item['before']['node'] for item in request['times']}
                for row in [target] + target.get('parts', []):
                    for route in row.get('usd', {}).values():
                        time = route.get('time') or {}
                        if time.get('node') in adapters:
                            time['configuration'] = request['configuration']
                return 'Reloaded {}.'.format(os.path.basename(request['file']))

            def reload_file(entries):
                if [entry['source'] for entry in entries] != [selected] or not dialog.reload_button.isEnabled():
                    raise ValueError('Connect the selected source before reloading its file.')
                return reread(check_selection)

            after_close = []
            def confirm(entries, selection=selection):
                nonlocal invalidated
                paths = [entry['source'] for entry in entries]
                if optional and not paths:
                    check_selection()
                    if target is None:
                        self.source_changed(role['id'], None, None, after_close)
                        return True
                    if target['roles'][role['id']].get('stage_default'):
                        try:
                            with busy_cursor():
                                self.scene.preflight(preset, [target])
                            check_selection()
                        except (ValueError, RuntimeError):
                            invalidated = True
                            raise
                        return True
                    return self.change_connections([target], None, role['id'], selection_guard=check_selection,
                                                   quiet=True, after_close=after_close)
                blocker = outliner_edits_blocking_selection(paths, self.scene)
                if blocker:
                    raise ValueError(blocker)
                picked = [path for path in paths if usd_pick(path) or file_address(path)]
                if picked and not elements and len(paths) != 1:
                    raise ValueError('Choose one USD prim or file, or Maya objects only.')
                path = paths[0] if picked and not elements or not multiple else paths
                try:
                    with busy_cursor():
                        check_selection()
                        if target is not None:
                            self.scene.preflight(preset, [target])
                        identity = self.scene.source_identity(preset, role, path)
                        if isinstance(path, str) and len(selection.prim_routes(path)) > 1:
                            source = selection.sources[path]
                            address = usd_address(path)
                            filename = address[0] if address else identity['usd']['file']
                            if (usd_file_key(filename) != selection.stage_files[source['stage']]
                                    or source.get('proxy_uuid') and identity['usd']['proxy'][1] != source['proxy_uuid']):
                                raise ValueError('The USD source changed while choosing the prim.')
                        if not picked or elements:
                            expected = ([selection.sources[item]['identity'] for item in path] if multiple else
                                        selection.sources[path]['identity'])
                            if (identity['occurrences'] if multiple else identity) != expected:
                                raise ValueError('The source changed.')
                        check_selection()
                except (RuntimeError, ValueError) as error:
                    invalidated = True
                    raise ValueError(str(error) + ' Close this selector and choose again.') from error
                if target is None:
                    self.source_changed(role['id'], path, identity, after_close)
                    return True
                settings = dialog.source_options.changes() if dialog.source_options is not None else {}
                if settings:
                    return self.change_connections([target], {role['id']: path}, role['id'],
                        selection_guard=check_selection, quiet=True, after_close=after_close, **settings)
                return self.change_object(target, role, path, selection_guard=check_selection,
                                          after_close=after_close)

            dialog = source_selection_dialog(selection, self, object_type=kind if optional else role['label'], object_types=plural,
                                             title='Select {} Override'.format(kind) if optional else None,
                                             stage_default=stage_default,
                                             on_confirm=confirm, confirmation_text=(hint + choice_hint).strip(),
                                             guarded_confirmation=True, extra_button=(
                                                 'Add from USD file…' if elements and takes_prims else
                                                 'File…' if takes_paths else 'Browse USD file…' if takes_usd else
                                                 'File…' if takes_files else None),
                                             options_factory=(lambda parent: self.camera_selection_options(
                                                 parent, target, role, camera_draft)) if camera_options else None,
                                             extra_action=browse_file, selection_prompt=selection_prompt,
                                             focus_source=focus_source, focus_stage=focus_stage,
                                             on_reload=reload_file if binding else None, reload_source=selected if binding else None,
                                             observe_reload=lambda: self.scene.usd_reload_observation(binding, role, preset, target),
                                             unsaved_note=unsaved_note if takes_usd or takes_prims or takes_paths else None,
                                             outliner_note=self.scene.usd_stage_note if takes_usd else None)
            if limits:
                dialog.extra_button.setEnabled(False)
                dialog.extra_button.setToolTip(hint)
            if selector_placement is not None:
                screen, position, size = selector_placement
                if isValid(screen) and screen.availableGeometry().contains(QtCore.QRect(position, size).center()):
                    dialog.setScreen(screen)
                    dialog.resize(size)
                    dialog.move(position)
            try:
                observed = dialog.refresh_reload() if binding else None
                if first_open and binding and not binding.get('manual_only') and observed in ('unknown', 'changed'):
                    def check_open():
                        check_choice()
                        if not isValid(dialog) or dialog.choice_closed or dialog.cancel_requested:
                            raise ValueError('The source selector closed while opening.')
                    try:
                        reread(check_open, on_open=True)
                        dialog.refresh_reload()
                    except _SharedUsdReload:
                        dialog.refresh_reload()
                    except (OSError, RuntimeError, ValueError) as error:
                        if not isValid(dialog) or not isValid(self) or dialog.choice_closed:
                            return
                        try:
                            check_open()
                        except ValueError:
                            return
                        target = self.scene.usd_picker_snapshot(preset, target, binding['file'])
                        dialog.show_feedback('Could not reload the connected USD file. ' + str(error), failed=True)
                elif first_open and opening_error:
                    dialog.show_feedback(opening_error, failed=True)
                elif browse_warning:
                    dialog.show_feedback(browse_warning, failed=True)
                dialog_exec(dialog)
            except RuntimeError:
                if isValid(self) and isValid(dialog): raise
            finally:
                extra = isValid(dialog) and getattr(dialog, 'extra_requested', False)
                if extra:
                    paths = [entry['source'] for entry in dialog.pending.contributions]
                    if optional:
                        stage_default = dialog.stage_default_chosen
                if isValid(dialog): dialog.deleteLater()
                if invalidated and isValid(self):
                    with busy_cursor():
                        self.refresh_scene()
            for present in after_close:
                try:
                    check_owner()
                except ValueError:
                    return
                present()
            if not extra or not isValid(self):
                return
            filename = selected_filename
            if filename and takes_paths:
                # Any file gives its path; a USD file also lists its prims when the object takes them.
                if filename not in self.path_files:
                    self.path_files.append(filename)
                if takes_usd and filename.lower().endswith(USD_FILE_EXTENSIONS) and filename not in self.usd_files:
                    self.usd_files.append(filename)
                added = file_choice(filename)
            elif filename and filename.lower().endswith(USD_FILE_EXTENSIONS):
                if filename not in self.usd_files:
                    self.usd_files.append(filename)
                added_usd_file = filename
            elif filename:
                if file_sequence(filename) not in self.geometry_files:
                    self.geometry_files.append(file_sequence(filename))
                added = file_choice(file_sequence(filename))
            try:
                check_choice()
            except ValueError:
                return

    def maya_source_inventory(self, preset, role, target, multiple):
        """Select…'s Maya objects and Bifrost outputs for one role, discovered for that role alone and, for an output,
        only in the graph it may come from. Each row's identity reuses the plugs discovery resolved; Use selection
        resolves them again. Returns the choices, the rows and a hint for the selector."""
        own = next(item for item in preset['sources'] if item['id'] == role['id'])
        scope = dict(preset, sources=[own], mappings=[item for item in preset['mappings'] if item['source'] == role['id']])
        choice_hint = ''
        if role.get('provider') == 'bifrost':
            graphs = {target['key'][0]} if target else {item['key'][0] for item in self.selected_targets()}
            if len(graphs) != 1 and not multiple:
                raise ValueError('Select targets within one graph to choose an internal Bifrost output.')
            if len(graphs) != 1:
                choice_hint = ' Select targets within one graph to list its outputs; an empty array is still available.'
            choices = self.scene.sources(scope, output_graphs=sorted(graphs) if len(graphs) == 1 else []).get(role['id'], {})
        else:
            choices = self.scene.sources(scope).get(role['id'], {})
        inventory = []
        for path, plugs in choices.items():
            address = output_address(path)
            inventory.append(dict(id=path, provider='bifrost' if address else 'maya',
                path='/' + address[0].strip('|').replace('|', '/') + address[1] + '/' + address[2] if address else
                     path if path.startswith('|') else '|' + path,
                label=scene_label(path), aggregate=role.get('contribution') == 'array',
                node_type='bifrostGraphShape' if address else self.scene.commands.nodeType(path) if value_role(role) else
                          role['nodes'].get('shape') or role['nodes']['transform'],
                identity=self.scene.source_identity(preset, role, path, plugs=plugs)))
        return choices, inventory, choice_hint

    def compatible_usd_prims(self, preset, role, filename):
        """Use the same eligibility checks for browsing a file and for listing prims on saved stages."""
        facts = self.scene.source_usd_facts(role, filename)
        stage = 'file:' + filename
        mesh_check = None
        if takes_geometry_sources(role):
            mesh_check = stock_usd_classifier(facts)
            port_type = 'Object' if role.get('element_layout') else next(
                mapping['port_type'] for mapping in preset['mappings'] if mapping['source'] == role['id'])
        for item in facts['prims']:
            path = item['path']
            if mesh_check is not None:
                try:
                    check = mesh_check(path, port_type)
                except ValueError:
                    continue
            elif usd_attribute_role(role):
                if item['property_type'] != role['usd_type']:
                    continue
            elif render_settings_role(role):
                if not item['render_settings']:
                    continue
            elif not usd_type_matches(item['type'], usd_object_type(role)):
                continue
            choice = usd_choice(filename, path)
            entry = dict(id=choice, provider='usd', stage=stage, usd_file=filename, path=path, node_type=item['type'], available=True)
            if mesh_check is not None and role.get('element_layout'):
                entry['identity'] = self.scene.usd_mesh_identity(preset, role, choice, facts, check)
            yield entry

    def geometry_inventory(self, preset, role, takes_prims):
        """List USD prims the stock reader can deliver and files of a supported geometry format."""
        stages, tips, folders, inventory = {}, {}, {}, []
        mapping = next(mapping for mapping in preset['mappings'] if mapping['source'] == role['id'])
        for filename in self.usd_files if takes_prims else ():
            key = 'file:' + filename
            try:
                prims = list(self.compatible_usd_prims(preset, role, filename))
            except (OSError, RuntimeError, ValueError) as error:
                stages[key], tips[key] = os.path.basename(filename) + ' (cannot be read)', str(error)
                continue
            if prims:
                stages[key], tips[key] = os.path.basename(filename), filename
                inventory.extend(prims)
        for path in self.geometry_files:
            if file_reader_kind(path) not in file_readers_for(role, preset):
                continue
            folder = os.path.dirname(path)
            folders['dir:' + folder] = folder
            try:
                self.scene.file_check(role, mapping, file_choice(path))
                reason = ''
            except (OSError, RuntimeError, ValueError) as error:
                reason = str(error)
            inventory.append(dict(id=file_choice(path), provider='file', stage='dir:' + folder,
                                  path='/' + os.path.basename(path), node_type='', available=not reason, description=reason))
        return stages, tips, folders, inventory

    def path_inventory(self):
        """Each file chosen for a string input, under its folder. A file since moved or deleted is grey, with the reason."""
        folders, inventory = {}, []
        for path in self.path_files:
            folder = os.path.dirname(path)
            folders['dir:' + folder] = folder
            try:
                path_check(file_choice(path))
                reason = ''
            except ValueError as error:
                reason = str(error)
            inventory.append(dict(id=file_choice(path), provider='file', stage='dir:' + folder,
                                  path='/' + os.path.basename(path), node_type='', available=not reason, description=reason))
        return folders, inventory

    def note_open_usd_files(self, inventory, role=None, targets=()):
        """Name open stages and warn for a file pick that would use a read-only opener."""
        filenames = {item['usd_file'] for item in inventory if item.get('usd_file')}
        keys = {filename: usd_file_key(filename) for filename in filenames}
        proxies = {key: [] for key in keys.values()}
        if not proxies:
            return
        try:
            stages = query_list(self.scene.commands.ls(type='mayaUsdProxyShape', long=True))
        except (RuntimeError, ValueError):
            return
        for proxy in sorted(stages):
            try:
                filename = self.scene.usd_stage_file(proxy)
            except (OSError, RuntimeError, ValueError):
                continue
            names = proxies.get(usd_file_key(filename))
            if names is not None:
                names.append(proxy)
        notices = {}
        for item in inventory:
            filename = item.get('usd_file')
            if not filename:
                continue
            matching = proxies[keys[filename]]
            item['open_proxies'] = tuple(matching)
            if not role or not matching:
                continue
            binding = item['stage']
            if binding not in notices:
                modes = []
                for target in targets:
                    route = target.get('usd', {}).get(role['id'], {})
                    stage = route.get('stage') or {}
                    current = ('file:' + stage['file'] if stage.get('file') else
                               'outliner:' + stage['proxy'] if stage.get('proxy') else None)
                    if current == binding and route.get('opener'):
                        # A bound opener keeps its own setting. A driven port can evaluate to read-only.
                        mode = usd_opener_read_only(self.scene.commands, target['key'][0], route['opener'])
                        modes.append(mode is not False)
                    else:
                        modes.append(role['usd'].get('read_only', True))
                notice = ''
                if any(modes or [role['usd'].get('read_only', True)]):
                    names = [proxy_label(proxy) for proxy in matching]
                    labels = [proxy if names.count(name) > 1 else name for proxy, name in zip(matching, names)]
                    notice = '{} is open as {}. Opening it read-only in Bifrost may lock its layer in Maya.'.format(
                        os.path.basename(filename), ', '.join(labels))
                notices[binding] = notice
            item['lock_notice'] = notices[binding]

    def usd_inventory(self, role):
        """Inspect each saved file once, retaining the supported file and proxy bindings for its prims."""
        c = self.scene.commands
        stages, tips, inventory = {}, {}, []
        files = dict.fromkeys(self.usd_files)
        inspected = {}

        def file_prims(filename):
            if filename not in inspected:
                inspected[filename] = list(self.compatible_usd_prims(self.preset, role, filename))
            return inspected[filename]

        proxies = [] if usd_files_only(self.preset, role) else query_list(c.ls(type='mayaUsdProxyShape', long=True))
        for proxy in sorted(proxies):
            key, label = 'outliner:' + proxy, proxy_label(proxy)
            try:
                filename = self.scene.usd_stage_file(proxy)
                prims = file_prims(filename)
                if prims:
                    proxy_uuid = self.scene.node_uuid(proxy)
                    inventory.extend(dict(prim, stage=key, id=usd_stage_choice(proxy, prim['path']), proxy_uuid=proxy_uuid)
                                     for prim in prims)
                    stages[key], tips[key] = label, filename
                    files[filename] = None
            except (OSError, RuntimeError, ValueError) as error:
                maker = self.scene.usd_stage_maker(proxy) if not c.getAttr(proxy + '.filePath') else None
                stages[key] = label + (' (made by {})'.format(maker) if maker else ' (never saved)'
                                       if not c.getAttr(proxy + '.filePath') else ' (cannot be read)')
                tips[key] = str(error)
        for filename in files:
            key = 'file:' + filename
            try:
                prims = file_prims(filename)
                if prims:
                    inventory.extend(prims)
                    stages[key], tips[key] = os.path.basename(filename), filename
            except (OSError, RuntimeError, ValueError) as error:
                stages[key], tips[key] = os.path.basename(filename) + ' (cannot be read)', str(error)
        return stages, tips, inventory

    def display_roles(self):
        roles = []
        for source in self.preset['sources'] if self.preset else ():
            role = dict(source)
            if (geometry_role(role) and re.fullmatch(r'(Geometry|Geometries|Mesh|Meshes|Curve|Curves)( \(\d+\))?', role['label'])):
                families = geometry_families(role)
                if len(families) > 1:
                    role['label'] = 'Mesh or curve'
                else:
                    kind = 'Mesh' if families == ['mesh'] else 'Curve'
                    role['label'] = plural_object_label(kind) if collection_role(role) else kind
            roles.append(role)
        labels = object_role_labels(roles)
        return [dict(role, label=labels[role['id']]) for role in roles]

    def remember_saved_example(self, preset, key, lifetime):
        self.authored_example = (deepcopy(preset), key, lifetime)

    def render(self):
        if not isValid(self): return
        roles = self.display_roles()
        previous = {target['key'] for target in self.connected}
        targets = self.view['targets']
        authored = None
        if self.authored_example and self.authored_example[0] == self.preset:
            _, key, lifetime = self.authored_example
            authored = next((t for t in targets if t['key'] == key), None)
            if authored:
                observed = authored.get('graph_lifetime')
                if observed is None:
                    try:
                        observed = self.scene.graph_lifetime(key[0])
                    except (ImportError, RuntimeError, ValueError):
                        observed = None
                if lifetime != observed or authored['error']:
                    self.authored_example, authored = None, None
        self.pending_example_roles = self.unconfirmed_example_roles(authored, roles) if authored is not None else set()
        self.connected, self.available = split_assignments(targets, self.confirmed_local_assignments, authored,
                                                          needs_confirmation=bool(self.pending_example_roles))
        connected_keys = {(target['key'], target.get('graph_lifetime')) for target in self.connected}
        self.confirmed_local_assignments = [target for target in self.confirmed_local_assignments
                                            if (target['key'], target['graph_lifetime']) in connected_keys]
        if authored is not None and any(t is authored for t in self.connected):
            self.authored_example = None
        for target in self.connected:
            if (target is authored or target.get('dedicated_mesh')) and 'parts' in target and not target['referenced']:
                if assignment_is_complete(target) and all(t['key'] != target['key'] for t in self.confirmed_local_assignments):
                    self.confirmed_local_assignments.append(target)
        self.assignment_options = {}
        if self.preset and 'targets' in self.preset:
            for target in self.available:
                graph, instances = target['key']
                self.assignment_options.setdefault(graph, {})[instances] = target
            self.available = []
            for graph, options in self.assignment_options.items():
                first = next(iter(options.values()))
                lifetime, instances, explicit = self.assignment_choice.get(graph, (None, None, ()))
                valid_choice = (instances in options and lifetime == first['graph_lifetime']
                                and ambiguous_target_slots(options).issubset(explicit))
                preferred = next((t for t in options.values() if t.get('dedicated_mesh')), None)
                if preferred is not None and (not valid_choice or instances == preferred['key'][1]):
                    self.assignment_options[graph] = {preferred['key'][1]: preferred}
                    self.available.append(preferred)
                    if not valid_choice and graph in self.assignment_choice:
                        self.checked[preferred['key']] = False
                        del self.assignment_choice[graph]
                    continue
                if valid_choice:
                    self.available.append(options[instances])
                elif (graph not in self.assignment_choice and authored is not None
                      and authored['key'][0] == graph and authored['key'][1] in options):
                    self.assignment_choice[graph] = (authored['graph_lifetime'], authored['key'][1],
                                                     ambiguous_target_slots(options))
                    self.available.append(authored)
                else:
                    if graph in self.assignment_choice:
                        self.checked[first['key']] = False
                        del self.assignment_choice[graph]
                    self.available.append(first)
        self.assignment_choice = {graph: choice for graph, choice in self.assignment_choice.items()
                                  if graph in self.assignment_options}
        for target in self.connected:
            self.known_targets.add(target['key'])
        for target in self.available:
            if target['key'] in previous:
                # Returning targets start like a fresh window: choose objects again.
                self.source_choices.clear()
                self.source_identities.clear()
                self.explicit_sources.clear()
                self.checked.pop(target['key'], None)
        self.heading.setText('Connections' + (' for ' + self.selected_name if self.selected_name else ''))
        self.targets_label.setText(self.graph_titles()[0])
        self.sources_label.setText('Object' if len(roles) == 1 else 'Objects')
        while self.sources_layout.count():
            item = self.sources_layout.takeAt(0)
            if item.widget():
                item.widget().hide()
                item.widget().deleteLater()
        self.pickers, self.source_headings = {}, {}
        for role in roles:
            choices = self.view['sources'].get(role['id'], {})
            selected = self.source_choices.get(role['id']) if role['id'] in self.explicit_sources else None
            picked = isinstance(selected, str) and bool(
                takes_usd_object(role) and usd_pick(selected)
                or (file_readers_for(role, self.preset) or path_role(self.preset, role)) and file_address(selected)
                or takes_geometry_sources(role) and not maps_mesh_slot(self.preset, role) and usd_address(selected))
            valid = (True if picked else
                     isinstance(selected, (list, tuple)) and all(path in choices or role.get('element_layout')
                         and usd_address(path) for path in selected)
                     and (bool(selected) or preset_target_kind(self.preset) != 'graph')
                     if collection_role(role) else selected in choices)
            if not valid:
                selected = None
            elif selected is not None and role['id'] in self.source_identities:
                try:
                    if self.scene.source_identity(self.preset, role, selected) != self.source_identities[role['id']]:
                        selected = None
                except (RuntimeError, ValueError):
                    selected = None
            if selected is None:
                self.source_identities.pop(role['id'], None)
            self.source_choices[role['id']] = selected
            card = QtWidgets.QWidget()
            card.setStyleSheet('QWidget#sourceCard { background: #1f1f1f; }')
            card.setObjectName('sourceCard')
            card_layout = QtWidgets.QVBoxLayout(card)
            card_layout.setContentsMargins(8, 6, 8, 8)
            card_layout.setSpacing(6)
            heading = ui_label(role['label'], card, ElidedLabel)
            heading.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Preferred)
            self.source_headings[role['id']] = heading
            card_layout.addWidget(heading)
            picker = QtWidgets.QPushButton()
            picker.setProperty('mainAction', True)
            picker.setMinimumHeight(self.action_height)
            picker.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Fixed)
            picker.setAutoDefault(False)
            picker.setProperty('accent', True)  # Blue, as every Select… that is the next step.
            picker.setEnabled(bool(choices) or collection_role(role) or takes_usd_object(role) or bool(file_readers_for(role, self.preset))
                              or path_role(self.preset, role))
            card_layout.addWidget(picker)
            picker.clicked.connect(lambda checked=False, source_role=role: self.select_source(source_role))
            self.pickers[role['id']] = picker
            self.sources_layout.addWidget(card)
        while self.targets_layout.count():
            button = self.targets_layout.takeAt(0).widget()
            button.hide()
            button.deleteLater()
        self.target_buttons = {}
        # The Object cards' own heights: the area's hint skips cards Qt has not shown, as during this render.
        cards = [self.sources_layout.itemAt(index).widget() for index in range(self.sources_layout.count())]
        cards_height = (sum(card.sizeHint().height() for card in cards)
                        + max(0, len(cards) - 1) * self.sources_layout.spacing())
        self.targets_layout.setContentsMargins(*[TARGET_LIST_PADDING] * 4)
        padding = self.targets_layout.contentsMargins()
        row_height = cards[0].sizeHint().height() - padding.top() - padding.bottom() if cards else 0
        # Use the card height unless slightly shorter graph rows can show every choice without scrolling.
        count = len(self.available)
        fit_height = (cards_height - padding.top() - (count - 1) * self.targets_layout.spacing()) // count if count else 0
        for target in self.available:
            graph, compound = target['key']
            pending = self.needs_target_choice(target)
            caption = 'Choose targets to enable this graph.' if pending else instances_label(self.preset, compound)
            button = TargetButton(graph_label(graph), caption, self.targets_content)
            if button.minimumHeight() <= fit_height < row_height:
                button.setMinimumHeight(fit_height)
            else:
                button.setMinimumHeight(max(button.minimumHeight(), row_height))
            tip = caption if pending else instances_path(compound)
            button.setToolTip(graph + ' ' + tip + ('\n' + target['error'] if target['error'] else ''))
            options = self.assignment_options.get(graph)
            default = len(options) == 1 if options else target['automatic'] or len(self.available) == 1
            if target is authored:
                default = True
            if options and not target['referenced'] and any(state.get('source_conflict') for state in target['roles'].values()):
                default = False
            if pending:
                self.checked[target['key']] = False
            checked = self.checked.setdefault(target['key'], default)
            button.setChecked(checked)
            button.setEnabled(not pending)
            if checked:
                self.known_targets.add(target['key'])
            button.toggled.connect(lambda checked, key=target['key']: self.check_target(key, checked))
            self.target_buttons[target['key']] = button
            row = button
            if options and len(options) > 1:
                if pending:
                    # The row toggle is disabled, so its active action must be a sibling.
                    row = QtWidgets.QWidget()
                    row.setObjectName('graphAssignment')
                    row.setStyleSheet('QWidget#graphAssignment { background: #262626; }')
                    line = QtWidgets.QHBoxLayout(row)
                    line.setContentsMargins(0, 0, self.layout_pixels(8), 0)
                    line.setSpacing(self.layout_pixels(6))
                    line.addWidget(button, 1)
                else:
                    line = button.layout()
                choose = QtWidgets.QPushButton('Choose targets…' if pending else 'Change targets…')
                choose.setAutoDefault(False)
                choose.setMinimumHeight(self.layout_pixels(23))
                set_accent(choose, pending)
                choose.clicked.connect(lambda checked=False, graph=graph: self.choose_graph_targets(graph))
                line.addWidget(choose, 0, QtCore.Qt.AlignVCenter)
            self.targets_layout.addWidget(row)
        heights = [max(button.minimumHeight(), button.sizeHint().height()) for button in self.target_buttons.values()]
        rows_height = (sum(heights[:3]) + max(0, min(3, len(heights)) - 1) * self.targets_layout.spacing()
                       + padding.top() + padding.bottom())
        height = max(cards_height, rows_height)
        self.targets_list.setFixedHeight(height)
        # Rows that all fit but for the bottom padding take less of it, rather than scroll a sliver.
        rows_end = padding.top() + sum(heights) + max(0, len(heights) - 1) * self.targets_layout.spacing()
        if rows_end <= height < rows_end + padding.bottom():
            self.targets_layout.setContentsMargins(padding.left(), padding.top(), padding.right(), height - rows_end)
        self.setup.setVisible(bool(self.available))
        # Hidden setup leaves 14px after the preset row; add 4px to match the 18px below help.
        self.help_gap.changeSize(0, self.help_block.layout().spacing() if self.available else 4,
                                 QtWidgets.QSizePolicy.Minimum, QtWidgets.QSizePolicy.Fixed)
        self.layout().invalidate()
        self.prefill_sources(roles)
        self.render_connections(roles)
        self.update_help()

    def graph_titles(self):
        """The list's and the table column's titles: a preset that targets a graph's own inputs names graphs alone."""
        if self.preset and preset_target_kind(self.preset) == 'graph':
            return 'Bifrost Graphs', 'Graph'
        return 'Bifrost Graphs and Compounds', 'Graph and Compound'

    def choose_graph_targets(self, graph):
        options = self.assignment_options.get(graph, {})
        if len(options) < 2:
            return
        check_owner = _selection_owner_guard(self)
        preset = self.preset
        lifetime = next(iter(options.values()))['graph_lifetime']
        confirmation = self.assignment_choice.get(graph)
        current = confirmation[1] if confirmation else None
        chosen = pick_graph_targets(self, graph, preset['targets'], options, current)
        if chosen is None:
            return
        try:
            check_owner()
            if self.preset is not preset:
                return
            with busy_cursor():
                self.refresh_scene()
            check_owner()
        except ValueError:
            return
        if self.preset is not preset:
            return
        fresh = self.assignment_options.get(graph, {})
        if chosen not in fresh or fresh.keys() != options.keys() or fresh[chosen]['graph_lifetime'] != lifetime:
            for target in self.available:
                if target['key'][0] == graph:
                    self.checked[target['key']] = False
            self.feedback = 'The available targets changed. Review the graph and choose again.'
            self.render()
            return
        previous = (graph, current)
        if self.authored_example and self.authored_example[1][0] == graph and self.authored_example[1] != (graph, chosen):
            self.authored_example = None
        self.checked[graph, chosen] = self.checked.pop(previous, False)
        self.assignment_choice[graph] = (lifetime, chosen, ambiguous_target_slots(fresh))
        self.feedback = ''
        self.render()

    def connected_objects_help(self):
        if not self.connected:
            return ''
        roles = self.preset['sources']
        graphs = {target['key'][0] for target in self.connected}
        kinds = {readable_name(role['nodes'].get('shape') or role['nodes']['transform']).lower() if 'nodes' in role
                 else role['label'].lower() for role in roles}
        kind = next(iter(kinds)) if len(kinds) == 1 else 'object'
        if len(roles) > 1 or len(self.connected) > len(graphs):
            kind = plural_object_label(kind)
        return "Use Select… below to change {} graph's {}.".format('the' if len(graphs) == 1 else 'a', kind)

    def update_help(self):
        roles = self.display_roles()
        selected = self.selected_targets()
        graphs = {target['key'][0] for target in selected}
        choice = self.source_choices.get(roles[0]['id']) if len(roles) == 1 else None
        names = ([scene_label(item) for item in choice] or ['Empty array'] if isinstance(choice, (list, tuple))
                 else [scene_label(choice)] if choice is not None else ['Object' if len(roles) == 1 else 'Objects'])
        if len(graphs) == 1:
            graph_name = graph_label(next(iter(graphs)))
        else:
            destinations = graphs or {target['key'][0] for target in self.available}
            graph_name = 'Graphs' if len(destinations) > 1 else 'Graph'
        button, full = self.connect_button, connect_label(None, names, graph_name)
        button.setText(full)  # Measured with the full text, so the style's least width cannot hide in the padding.
        padding = button.sizeHint().width() - button.fontMetrics().horizontalAdvance(full)
        text = connect_label(button.fontMetrics(), names, graph_name, button.maximumWidth() - padding)
        button.setText(text)
        button.setToolTip(full if text != full else '')
        missing = [role['label'] for role in roles if self.source_choices.get(role['id']) is None
                   and not role.get('usd', {}).get('optional')]
        issue = next((target['error'] or 'The target graph is locked or referenced.' for target in selected
                      if target['error'] or not target['writable']), '')
        if not issue:
            for role in roles:
                chosen = self.source_choices.get(role['id'])
                if role.get('provider') == 'bifrost' and chosen:
                    paths = chosen if isinstance(chosen, (list, tuple)) else [chosen]
                    if any(graphs != {output_address(path)[0]} for path in paths):
                        issue = 'Choose an output from the selected graph.'
                        break
        has_choice = any(self.source_choices.get(role['id']) is not None for role in roles)
        self.connect_button.setEnabled(bool(selected) and has_choice and not missing and not issue)
        pending = [graph_label(target['key'][0]) for target in self.available if self.needs_target_choice(target)]
        target_help = bool(pending and not selected)
        if not self.preset:
            help_text = ('Preset {} is unavailable. Restore its file or choose another mapping preset.'.format(self.selected_name)
                         if self.selected_name else 'Create a preset in Define Mapping Presets.')
        elif not self.available:
            help_text = ('All compatible graphs are shown in Connections below.' if self.connected else
                         'No compatible Bifrost graphs found for this preset. Check its graph inputs, then Refresh.'
                         if preset_target_kind(self.preset) == 'graph' else
                         'No compatible Bifrost graphs found for this preset. Add a compatible root target, then Refresh.')
        elif target_help:
            if len(pending) == 1:
                help_text = 'To select {}, click Choose targets… and confirm your choices.'.format(pending[0])
            else:
                help_text = 'Click Choose targets… on a graph and confirm its targets to enable it for selection.'
        elif not selected:
            help_text = ('Select Bifrost graphs to connect.' if len({target['key'][0] for target in self.available}) > 1
                         else 'Select a Bifrost graph to connect.')
        elif missing:
            help_text = 'Select ' + ', '.join(missing) + ' to connect.'
        elif issue:
            help_text = issue
        else:
            help_text = 'Click Connect to make connections.'
        details = [text for text in [self.feedback] + self.view['errors'] if text]
        self.help.setStyleSheet('color: ' + STATUS_YELLOW + ';' if target_help else '')
        self.help.setText(help_text + ('\n' + '\n'.join(details) if details else ''))
        object_help = self.connected_objects_help()
        self.help.setMinimumHeight(0 if object_help else 30)
        self.object_help.setText(object_help)
        self.object_help.setVisible(bool(object_help))

    def camera_options_available(self, role):
        """Whether the preset provides saved-file camera controls for this role."""
        return bool(role.get('usd', {}).get('file_only'))

    def camera_selection_options(self, parent, target, role, draft):
        state = target['roles'][role['id']]
        parts = [part for part in planned_parts([target]) if part.get('part') == role['usd'].get('target')]
        route = parts[0].get('usd', {}).get(role['id'], {}) if len(parts) == 1 else {}
        reason = target['error'] or route.get('stage_note') or route.get('prim_note') or (
            '' if target['writable'] else 'The camera target is read-only.')
        snapshot = route.get('time')
        port = role['usd']['time'] if snapshot else ''
        owner = target_label(parts[0]['key'][1]) if snapshot else ''
        usd_reason, mode, value = reason, 'external', 1.0
        if snapshot and snapshot['kind'] == 'literal':
            mode, value = 'keep', snapshot['value']
        elif snapshot and snapshot['kind'] == 'managed':
            mode = 'follow' if snapshot['controls']['follow_timeline']['value'] else 'fixed'
            value = snapshot['controls']['fixed_time_code']['value']
            if snapshot['consumers'] != [parts[0]['key'][1] + '.' + role['usd']['time']]:
                usd_reason = 'This time source is shared; edit it in Bifrost.'
            elif route.get('stage') and snapshot['configuration']['file'] != route['stage'].get('file'):
                usd_reason = 'The time source’s file configuration changed; review it in Bifrost.'
            elif any(control['drivers'] for control in snapshot['controls'].values()):
                usd_reason = 'These time controls have connected drivers; edit those drivers in Bifrost.'
        elif snapshot:
            usd_reason = snapshot.get('error') or 'Controlled by ' + snapshot.get('source', 'an existing Bifrost connection')
        usd = {'mode': mode, 'value': value, 'reason': usd_reason, 'port': port, 'target': owner,
               'has_time': bool(snapshot), 'mode_enabled': bool(snapshot) and not usd_reason,
               'value_enabled': bool(snapshot) and not usd_reason}
        return CameraSourceOptions(parent, state.get('source'), usd, draft)

    def camera_time_summary(self, target, role, state):
        if not self.camera_options_available(role) or state['status'] != 'Connected':
            return ''
        if usd_pick(state.get('source')):
            parts = [part for part in planned_parts([target]) if part.get('part') == role.get('usd', {}).get('target')]
            snapshot = parts[0].get('usd', {}).get(role['id'], {}).get('time') if len(parts) == 1 else None
            if not snapshot:
                return ''
            if snapshot['kind'] == 'literal':
                return 'USD time: {:g} (port value)'.format(snapshot['value'])
            if snapshot['kind'] == 'managed':
                controls = snapshot['controls']
                if any(control['drivers'] for control in controls.values()):
                    return 'Time controlled in Bifrost'
                return 'Time: Maya timeline' if controls['follow_timeline']['value'] else 'USD time: {:g} (fixed)'.format(controls['fixed_time_code']['value'])
            return 'Time controlled in Bifrost'
        return ''

    def render_connections(self, roles):
        px = self.layout_pixels
        self.table.setHorizontalHeaderLabels(['Object Type', 'Objects', self.graph_titles()[1], 'Connection Status', ''])
        self.table.clearSpans()
        self.table.clearContents()
        count = len(self.connected) * len(roles)
        self.table.setRowCount(count or 1)
        self.table.horizontalHeader().setVisible(bool(count))
        if not count:
            self.table.setSpan(0, 0, 1, 5)
            self.table.setItem(0, 0, QtWidgets.QTableWidgetItem('No connections'))
            return
        colors = {'Connected': STATUS_GREEN, 'Partial': STATUS_YELLOW, 'Unselected': STATUS_YELLOW,
                  'Mapping changed': STATUS_YELLOW, 'Unavailable': STATUS_YELLOW, 'Disconnected': STATUS_RED}
        stage_types = {}
        for target_index, target in enumerate(self.connected):
            graph, compound = target['key']
            first = target_index * len(roles)
            for offset, role in enumerate(roles):
                row = first + offset
                state = target['roles'][role['id']]
                unselected = (state['source'] is None and not state['objects'] and not state.get('selection_observed')
                              and not (role.get('usd', {}).get('optional') and state.get('error'))
                              and not target['error'] and state['status'] in ('Partial', 'Disconnected'))
                default = unselected and state.get('stage_default')
                display_status = 'Optional' if default else 'Unselected' if unselected else state['status']
                objects = [scene_label(path) for path in state['objects']]
                kinds = []
                for path in dict.fromkeys(state['objects']):
                    try:
                        kind = self.scene.source_object_type(role, path, stage_types)
                    except (OSError, RuntimeError, ValueError):
                        kind = 'Unavailable'
                    if kind not in kinds:
                        kinds.append(kind)
                if not kinds and role.get('usd', {}).get('optional'):
                    kinds.append(readable_name(usd_object_type(role)) or 'USD Prim')
                destinations, paths = role_destinations(self.preset, compound, role)
                for column, text in ((0, ', '.join(kinds) or '—'), (2, graph_label(graph) + '\n' + destinations)):
                    item = QtWidgets.QTableWidgetItem(text)
                    item.setToolTip(graph + '\n' + paths if column == 2 else text)
                    self.table.setItem(row, column, item)
                picker = QtWidgets.QPushButton('Select…')
                picker.setFont(self.table.font())
                picker.setFixedWidth(self.select_button_width)
                picker.setMinimumHeight(max(self.layout_pixels(23), picker.fontMetrics().height() + 4))
                picker.setAutoDefault(False)
                picker.setEnabled((bool(self.view['sources'].get(role['id'])) or collection_role(role) or takes_usd_object(role)
                                   or bool(file_readers_for(role, self.preset)) or path_role(self.preset, role))
                               and target['writable'] and not target['error'] and not state.get('stage_note'))
                mapping_changed = state['status'] == 'Mapping changed'
                fixable = mapping_changed or (state['status'] in ('Partial', 'Disconnected')
                                              and state['source'] is not None and not state.get('stage_note'))
                if display_status in ('Connected', 'Unselected', 'Optional'):  # Select… is the row's step.
                    picker.setProperty('accent', True)
                elif not fixable:  # A row with Fix points there; a fault keeps the gray Select… outlined.
                    picker.setStyleSheet('QPushButton { border: 1px solid ' + colors[display_status] + '; } '
                                         'QPushButton:focus { border-width: 2px; }')
                picker.setToolTip('Change this object to update its mapped connections.'
                                  if state['source'] else 'Choose the object to repair this role.'
                                  + (' Current sources: ' + ', '.join(objects) if objects else ''))
                picker.clicked.connect(lambda checked=False, snapshot=target, source_role=role:
                                       self.select_source(source_role, snapshot))
                cell = QtWidgets.QWidget()
                object_line = QtWidgets.QHBoxLayout(cell)
                object_line.setContentsMargins(4, 2, 8, 2)
                object_line.setSpacing(px(8))
                names = ObjectNames(state['objects'])
                if state.get('stage_note'):
                    names.setText('Stage wired in Bifrost')
                    names.setToolTip(state['stage_note'])
                    picker.setToolTip(state['stage_note'])
                elif default:
                    stage = target.get('usd', {}).get(role['id'], {}).get('stage')
                    names.setText(empty_override_label(stage))
                    names.setToolTip('The compound uses the default from {}.'.format(stage['file'] or stage['proxy']) if stage else
                                     'The prim override is empty. This stage has no USD source.')
                    picker.setToolTip('Choose a prim override or use the stage default.')
                elif unselected:
                    names.setText('< click Select…')
                    names.setStyleSheet('color: ' + colors['Unselected'] + ';')
                elif collection_role(role) and (state['source'] == [] or
                        state.get('selection_observed') and not state['objects']):
                    names.setText('Empty array')
                names.setFont(self.table.font())
                object_line.addWidget(picker, 0, QtCore.Qt.AlignVCenter)
                time_summary = self.camera_time_summary(target, role, state)
                if time_summary:
                    names.setToolTip(source_tooltip(state['objects']) + '\n' + time_summary + '\nChange camera time in Select…')
                    names.setSizePolicy(QtWidgets.QSizePolicy.Ignored, QtWidgets.QSizePolicy.Fixed)
                    timing = ElidedLabel(time_summary)
                    timing.setFont(names.font())
                    timing.setSizePolicy(names.sizePolicy())
                    timing.setToolTip(names.toolTip())
                    lines = QtWidgets.QVBoxLayout()
                    lines.setSpacing(0)
                    lines.setAlignment(QtCore.Qt.AlignVCenter)
                    lines.addWidget(names)
                    lines.addWidget(timing)
                    object_line.addLayout(lines, 1)
                else:
                    object_line.addWidget(names, 1)
                self.table.setCellWidget(row, 1, cell)
                default_height = self.table.verticalHeader().defaultSectionSize()
                self.table.setRowHeight(row, default_height)
                status = QtWidgets.QWidget()
                status_layout = QtWidgets.QHBoxLayout(status)
                status_layout.setContentsMargins(4, 2, 4, 2)
                status_layout.setSpacing(px(8))
                label = QtWidgets.QLabel('Connected, payload not verified' if state.get('tier') == 'typed'
                                         and display_status == 'Connected' else display_status)
                label.setFont(self.table.font())
                label.setWordWrap(display_status == 'Mapping changed' or state.get('tier') == 'typed')
                stage = usd_stage_address(state['source'])
                note = self.scene.usd_stage_note(stage[0]) if stage else ''  # The graph reads the stage as saved.
                label.setToolTip(state.get('error', '') or state.get('note', '') or note or target['error'] or (
                    'Bifrost accepts this wire and the types match. The connector cannot read what it carries.'
                    if state.get('tier') == 'typed' else ''))
                if display_status in colors:
                    label.setStyleSheet('color: ' + colors[display_status] + ';')
                status_layout.addWidget(label)
                if fixable:
                    fix = QtWidgets.QPushButton('Fix')
                    fix.setProperty('accent', True)
                    fix.setMinimumSize(px(FIX_BUTTON_WIDTH), px(23))
                    fix.setEnabled(mapping_changed or target['writable'] and not target['error'] and state['source'] is not None)
                    fix.clicked.connect(lambda checked=False, snapshot=target, source_role=role: self.fix_role(snapshot, source_role))
                    status_layout.addWidget(fix, 0, QtCore.Qt.AlignVCenter)
                status_layout.addStretch()
                self.table.setCellWidget(row, 3, status)
                # Unselect takes one object off; on its graph's last connected object the button reads Disconnect, since
                # that disconnects the graph. Plain gray: neither is ever the suggested step.
                wired = [item['id'] for item in roles if target['roles'][item['id']]['status'] != 'Disconnected']
                button = QtWidgets.QPushButton('Disconnect' if wired == [role['id']] else 'Unselect')
                button.setFixedWidth(self.disconnect_button_width)
                button.setMinimumHeight(px(23))
                button.setEnabled(target['writable'] and not target['error'] and state['status'] != 'Disconnected'
                                  and not state.get('stage_note'))
                button.clicked.connect(lambda checked=False, snapshot=target, source_role=role: self.break_role(snapshot, source_role))
                action = QtWidgets.QWidget()
                action_layout = QtWidgets.QHBoxLayout(action)
                action_layout.setContentsMargins(4, 2, 4 + TABLE_EDGE, 2)
                action_layout.addWidget(button, 0, QtCore.Qt.AlignVCenter)
                self.table.setCellWidget(row, 4, action)

    def connect_selected(self):
        if not isValid(self): return False
        check_owner = _selection_owner_guard(self)
        targets = self.selected_targets()
        if not targets:
            return False
        try:
            with busy_cursor():
                preset, sources, identities = deepcopy(self.preset), deepcopy(self.source_choices), deepcopy(self.source_identities)
                if 'targets' in preset or any(path is not None and key not in self.explicit_sources for key, path in sources.items()):
                    # Recheck assignments and choices inferred from wiring before applying them.
                    self.refresh_scene()
                    check_owner()
                    if {item['key'] for item in self.selected_targets()} != {item['key'] for item in targets}:
                        return False
                for role in preset['sources']:
                    path = sources.get(role['id'])
                    blocker = outliner_edits_blocking_selection(path if isinstance(path, (list, tuple)) else [path], self.scene)
                    if blocker:
                        raise ValueError(blocker)
                    if path is None and role.get('usd', {}).get('optional'):
                        continue
                    if path is None or self.scene.source_identity(preset, role, path) != identities.get(role['id']):
                        raise ValueError('A selected source changed. Choose the objects again before connecting.')
                check_owner()
                if (self.preset != preset or self.source_choices != sources or self.source_identities != identities
                        or {item['key'] for item in targets} != {item['key'] for item in self.selected_targets()}):
                    raise ValueError('The preset, targets or pending choices changed before connecting.')
        except (RuntimeError, ValueError) as error:
            try: check_owner()
            except ValueError: return False
            ask(self, 'Connections', str(error), ['OK'], warning=True)
            self.refresh_scene()
            return False
        return self.change_connections(targets, sources)

    def break_role(self, target, role):
        """Unselect takes one object off its graph at once, since its Select… puts one back. A graph's last connected
        object reads Disconnect and asks first, as the graph then returns to the list above."""
        wired = [item['id'] for item in self.preset['sources'] if target['roles'][item['id']]['status'] != 'Disconnected']
        if wired != [role['id']]:
            return self.change_connections([target], None, role['id'])
        graph, compound = target['key']
        source = target['roles'][role['id']]['source']
        label = role['label'] + (' (' + scene_label(source) + ')' if source is not None else '')
        count = len(self.preset['sources'])
        if count > 1:
            if ask(self, 'Disconnect', ('Disconnect {graph}?\n\n{label} is its last connected object. Disconnecting it leaves '
                                        '{every} of its objects unselected, and {graph} returns to {title} above.').format(
                       graph=graph_label(graph), label=label, every='both' if count == 2 else 'all {}'.format(count),
                       title=self.graph_titles()[0]),
                   ['Cancel', 'Disconnect'], warning=True) == 'Disconnect':
                return self.change_connections([target], None, role['id'])
            return False
        message = ('Disconnect {} from {} {} in graph {}?\n\n'
                   "Only this row's target input connections and node attribute connections unused by other consumers "
                   'will be disconnected. Other rows will remain unchanged.').format(
                       label, 'targets' if isinstance(compound, tuple) else 'target', instances_label(self.preset, compound),
                       graph_label(graph))
        if compound == '/':
            message = ('Disconnect {} from the graph inputs in {}?\n\n'
                       'Only this row’s external connections will be disconnected. '
                       'Downstream wires and other rows will remain unchanged.').format(label, graph_label(graph))
        if ask(self, 'Disconnect', message, ['Cancel', 'Disconnect'], warning=True) == 'Disconnect':
            return self.change_connections([target], None, role['id'])
        return False

    def fix_role(self, target, role):
        state = target['roles'][role['id']]
        if state['status'] == 'Mapping changed':
            if ask(self, 'Update Mapping Preset',
                   'The graph no longer matches this preset. In Define Mapping Presets, drop this graph, '
                   'check its targets, then save the updated mapping.', ['Cancel', 'Edit Mapping']) == 'Edit Mapping':
                self.edit_mapping_requested.emit(self.selected_name)
            return
        source = state['source']
        if source is not None:
            self.change_connections([target], {role['id']: source}, role['id'], 'Connections Fixed')

    def change_object(self, target, role, source, selection_guard=None, after_close=None):
        if selection_guard is not None: selection_guard()
        if source is None:
            with busy_cursor():
                self.refresh_scene()
            return False
        elif source != target['roles'][role['id']]['source'] or target['roles'][role['id']]['status'] != 'Connected':
            return self.change_connections([target], {role['id']: source}, role['id'], 'Connections Updated',
                                           selection_guard=selection_guard, quiet=True, after_close=after_close)
        return True

    def change_connections(self, targets, sources, role_id=None, completion=None, selection_guard=None, quiet=False,
                           usd_sampling=None, usd_reload=False, after_close=None):
        """Quiet skips a completion box that would only repeat the row's own new state."""
        if not isValid(self): return False
        owner_visible = self.isVisible(); check_owner = _selection_owner_guard(self)
        preset, pending = deepcopy(self.preset), deepcopy(self.source_choices)
        keys = {item['key'] for item in self.selected_targets()}
        def check_intent():
            check_owner()
            if selection_guard is not None: selection_guard()
            if (self.preset != preset or role_id is None and sources is not None
                    and (self.source_choices != pending
                        or {item['key'] for item in self.selected_targets()} != keys)):
                raise ValueError('The preset, targets or pending choices changed during the operation.')
        applied, complete, failure, failure_error = False, False, None, None
        with busy_cursor():
            try:
                check_intent()
                sampling = {}
                if usd_sampling is not None:
                    sampling['usd_sampling'] = usd_sampling
                if usd_reload:
                    sampling['usd_reload'] = usd_reload
                plan = self.scene.plan(preset, targets, sources, role_id, **sampling)
                check_intent()
                added = self.scene.apply(preset, plan, check_intent=check_intent) or {}
                applied = True
                self.feedback = ''
            except (RuntimeError, ValueError) as error:
                self.feedback = failure = str(error); failure_error = error
            try: check_owner()
            except ValueError: return applied and failure is None
            if applied:
                edited_keys = {target['key'] for target in targets}
                confirmed = self.confirmed_example_sources
                if confirmed and confirmed[0][1] in edited_keys:
                    if role_id is None:
                        self.confirmed_example_sources = None
                    else:
                        confirmed[1].pop(role_id, None)
                if role_id is None and sources is not None and any(key in edited_keys for key, _ in self.pending_example_roles):
                    identities = {key: deepcopy(self.source_identities.get(key)) for key in sources}
                    self.confirmed_example_sources = (self.authored_example, identities)
            if applied and sources is not None:
                known = {target['key']: target for target in self.confirmed_local_assignments}
                known.update((target['key'], target) for target in targets if 'graph_lifetime' in target and not target['referenced'])
                self.confirmed_local_assignments = list(known.values())
            if applied and after_close is not None:
                # Validate while Cancel can still be observed. Rebuild the parent widgets after the modal closes.
                self.scan_scene()
                after_close.append(self.render)
            else:
                self.refresh_scene()
            try: check_owner()
            except ValueError: return applied and failure is None
            if applied:
                actual = {target['key']: target for target in self.view['targets']}
                optional = {role['id'] for role in preset['sources'] if role.get('usd', {}).get('optional')}
                complete = all(target['key'] in actual and all(
                    state['status'] == ('Disconnected' if sources is None
                                        or identity in optional and sources.get(identity) is None else 'Connected')
                    and (sources is None or state['source'] == sources.get(identity))
                    for identity, state in actual[target['key']]['roles'].items()
                    if role_id is None or identity == role_id)
                    for target in targets)
        if owner_visible and not self.isVisible(): return applied and failure is None
        if failure is not None:
            if selection_guard is not None:
                try: selection_guard()
                except (RuntimeError, ValueError): raise failure_error
            ask(self, 'Connections', failure, ['OK'], warning=True)
        elif applied:
            from html import escape
            notices = ['<span style="color: {}">New nodes were added to the graph <b>{}</b>.</span><br>{}'.format(
                STATUS_YELLOW, escape(graph_label(graph)), ', '.join(escape(node.lstrip('/')) for node in nodes))
                for graph, nodes in added.items()]
            paragraphs = []
            if not complete:
                self.feedback = 'Changes applied, but some mapped connections remain unresolved. Review the status below.'
                paragraphs.append(escape(self.feedback))
                completion = 'Connections Need Attention'
            elif completion:
                graph = targets[0]['key'][0]
                lines = (change_paths(plan['actions'], graph, sources) if plan['actions']
                         else ['The mapped connections were already correct.'])
                if lines or notices or not quiet:
                    heading = '{} → {}'.format(scene_label(sources[role_id]), graph_label(graph))
                    paragraphs.extend(['<b>' + escape(heading) + '</b>', *map(escape, lines)])
            paragraphs.extend(notices)
            if paragraphs:
                def present_result():
                    if not complete:
                        self.update_help()
                    options = {}
                    if added and hasattr(self.scene.commands, 'vnnCompoundEditor'):
                        options['on_open'] = lambda: deselect_new_stage_titles(added, self.scene.commands)
                    ask(self, completion or 'Connections Updated', '<br>'.join(paragraphs), ['OK'],
                        warning=not complete, rich=True, **options)
                if after_close is None:
                    present_result()
                else:
                    after_close.append(present_result)
        return applied and failure is None and (complete or selection_guard is not None)


# =====================================================================================================================
# Main window and entry point: the two tabs in one window, and show(), which the shelf command calls.
# =====================================================================================================================

def maya_main_window():
    """Maya's main window as a Qt widget, the connector window's parent; None when Maya has none, as in batch."""
    main_window_ptr = omui.MQtUtil.mainWindow()
    return wrapInstance(int(main_window_ptr), QtWidgets.QWidget) if main_window_ptr else None


class ConnectorWindow(QtWidgets.QDialog):
    def __init__(self, parent=None, store=None, scene=None):
        if parent is None:
            parent = maya_main_window()
        super(ConnectorWindow, self).__init__(parent)
        self.preset_store, self.connection_scene = store, scene
        self._switch_already_synced = False
        self.setWindowTitle("Bifrost Graph Connector")
        if cmds.about(ntOS=True):
            # Request native close explicitly without replacing unrelated window flags.
            self.setWindowFlag(QtCore.Qt.CustomizeWindowHint, True)
            self.setWindowFlag(QtCore.Qt.WindowContextHelpButtonHint, False)
            self.setWindowFlag(QtCore.Qt.WindowCloseButtonHint, True)
        elif cmds.about(macOS=True):
            self.setWindowFlags(QtCore.Qt.Tool)
        self.create_tabs()

    def create_tabs(self):
        self.define_mapping_wdg = DefineMapping(
            model=PresetEditor(self.preset_store) if self.preset_store is not None else None,
            capture=getattr(self.connection_scene, 'usd_capture', None))
        self.create_connections_wdg = MakeConnections(store=self.define_mapping_wdg.model.store, scene=self.connection_scene)
        self.define_mapping_wdg.read_graph_lifetime = getattr(self.create_connections_wdg.scene, 'graph_lifetime', None)
        self.define_mapping_wdg.example_ready.connect(self.create_connections_wdg.remember_saved_example)
        self.setMinimumWidth(840 + self.create_connections_wdg.object_column_extra)
        self.define_mapping_wdg.presets_changed.connect(
            lambda: self.sync_presets(scan=self.tab_widget.currentWidget() is self.create_connections_wdg))
        self.create_connections_wdg.preset_selected.connect(self.select_preset)
        self.create_connections_wdg.edit_mapping_requested.connect(self.open_mapping)
        self.create_connections_wdg.refresh_button.clicked.disconnect(self.create_connections_wdg.refresh)
        self.create_connections_wdg.refresh_button.clicked.connect(self.sync_presets)
        self.tab_widget = QtWidgets.QTabWidget()
        self.tab_widget.addTab(self.create_connections_wdg, "Make Connections")
        self.mapping_scroll = QtWidgets.QScrollArea()
        self.mapping_scroll.setWidgetResizable(True)
        self.mapping_scroll.setFrameShape(QtWidgets.QFrame.NoFrame)
        self.mapping_scroll.setHorizontalScrollBarPolicy(QtCore.Qt.ScrollBarAlwaysOff)
        self.mapping_scroll.setMinimumHeight(540)
        self.fitted = False  # Fit to the screen only when this window first opens.
        self.mapping_scroll.setWidget(self.define_mapping_wdg)
        self.tab_widget.addTab(self.mapping_scroll, "Define Mapping Presets")
        self.tab_widget.currentChanged.connect(self.tab_changed)
        self.sync_presets()
        if not self.define_mapping_wdg.model.presets:
            self.tab_widget.setCurrentIndex(1)
        layout = QtWidgets.QVBoxLayout(self)
        layout.setContentsMargins(11, 11, 11, 15)
        layout.addWidget(self.tab_widget, 1)  # Height the window gains goes to the tabs, not below them.
        self.resize(self.reference_opening_size().expandedTo(QtCore.QSize(self.sizeHint().width(), 0)))

    def reference_opening_size(self):
        px = connector_layout_pixels(self.define_mapping_wdg.table.horizontalHeader())
        return QtCore.QSize(px(897), px(850))

    def showEvent(self, event):
        """Fit the first opening to the active Maya font and the screen that holds this window."""
        super(ConnectorWindow, self).showEvent(event)
        if self.fitted:
            return
        self.fitted = True
        self.fit_opening_size()
        # The first layout pass can wrap a line it later unwraps, briefly raising the least height; fit again after it.
        QtCore.QTimer.singleShot(0, self.fit_opening_size)

    def fit_opening_size(self):
        if not isValid(self) or self.windowHandle() is None:
            return
        frame = self.windowHandle().frameMargins()
        screen = self.screen().availableGeometry()
        opening = self.reference_opening_size()
        frame_width = frame.left() + frame.right()
        available_width = max(1, screen.width() - frame_width)
        self.setMinimumWidth(min(840 + self.create_connections_wdg.object_column_extra, available_width))
        width = max(self.sizeHint().width(), opening.width() - frame_width)
        height = min(opening.height(), screen.height()) - frame.top() - frame.bottom()
        self.resize(min(width, available_width), max(1, height))
        bounds = self.frameGeometry()
        if not screen.contains(bounds):
            left = max(screen.left(), min(bounds.left(), screen.right() - bounds.width() + 1))
            top = max(screen.top(), min(bounds.top(), screen.bottom() - bounds.height() + 1))
            self.windowHandle().setFramePosition(QtCore.QPoint(left, top))

    def sync_presets(self, *, scan=True):
        """Reload the preset folder into both tabs; `scan` also rescans the scene for Make Connections."""
        editor = self.define_mapping_wdg
        model = editor.model
        presets, errors = load_editor_presets(model.store)
        if not model.dirty:
            if model.selected is not None:
                name = model.selected if model.selected in presets else preferred_preset(presets)
                if model.selected != name or model.saved != presets.get(name):
                    model.select(name)
                    editor.clear_capture()
            model.presets, model.errors = presets, errors
            editor.render()
        self.create_connections_wdg.feedback = '\n'.join(errors)
        self.create_connections_wdg.set_presets(presets, model.selected, scan=scan)

    def select_preset(self, name):
        editor = self.define_mapping_wdg
        change = name != editor.model.selected and editor.discard_guard()
        failure = None
        with busy_cursor():
            if change:
                try:
                    # select() rereads the chosen file. The shared refresh below lists the folder for both tabs.
                    editor.model.select(name)
                    editor.clear_capture()
                except (OSError, ValueError) as error:
                    failure = str(error)
            self.sync_presets()  # A cancelled dirty-draft prompt restores the shared selection.
        if failure is not None:
            editor.warn(failure)
        return failure is None and editor.model.selected == name

    def open_mapping(self, name):
        if self.select_preset(name):
            # select_preset() has just synchronized both tabs, so this switch need not repeat it.
            self._switch_already_synced = True
            try:
                self.tab_widget.setCurrentIndex(1)
            finally:
                self._switch_already_synced = False

    def tab_changed(self, index):
        # Both tabs reload the presets on every switch, so a file saved elsewhere shows at once. Only Make Connections
        # reads the scene, so the scene is scanned only when that tab becomes visible.
        if not self._switch_already_synced:
            connecting = self.tab_widget.widget(index) is self.create_connections_wdg
            if connecting:
                self.define_mapping_wdg.share_saved_example()
            self.sync_presets(scan=connecting)


_dialog_instance = None


def _clear_dialog(expected):
    global _dialog_instance
    if _dialog_instance is expected:
        _dialog_instance = None


def show():
    """Return and focus one valid dialog without resetting its state."""
    global _dialog_instance
    if _dialog_instance is None or not isValid(_dialog_instance):
        instance = ConnectorWindow()
        _dialog_instance = instance
        instance.destroyed.connect(lambda *unused: _clear_dialog(instance))
    elif (_dialog_instance.tab_widget.currentWidget() is _dialog_instance.create_connections_wdg
          and QtWidgets.QApplication.activeModalWidget() is None):
        _dialog_instance.create_connections_wdg.refresh_scene()
    _dialog_instance.show()
    _dialog_instance.raise_()
    _dialog_instance.activateWindow()
    # Runtime listeners outlive the dialog; this only restores records already in the scene.
    if not globals().get('_development_loading', False):
        start_render_settings_service()
    return _dialog_instance


if __name__ == "__main__":
    show()
