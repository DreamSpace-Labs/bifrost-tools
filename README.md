# Bifrost Tools

Bifrost Tools is the home for compounds, scripts, and example graphs that DreamSpace Labs shares for working with Autodesk Bifrost in Maya.

## Available tools

| Tool                    | What you can do with it                                                                                                                                 | Download                                                                                                                                 |
| ----------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------- |
| DS Compounds            | Project geometry from a camera, switch between Maya and USD camera values, build and sort arrays, and inspect graph values. Includes a Maya demo scene. | [DS Compounds 1.1.2.1](https://github.com/DreamSpace-Labs/bifrost-tools/releases/download/ds-compounds-1.1.2.1/DS-Compounds-1.1.2.1.zip) |
| Bifrost Graph Connector | Connect Maya objects, USD prims, and geometry files to graph inputs. Save the wiring as a preset and reuse it in another scene.                         | [Connector 0.5](https://github.com/DreamSpace-Labs/bifrost-tools/releases/download/connector-0.5-ds-1.0/Bifrost-Graph-Connector-0.5.zip) |

Tested on Maya 2027.3, Bifrost 3.3.0.16

## Install DS Compounds

Copy the whole `DS_Compounds` folder into your personal compounds folder. Replace the previous `DS_Compounds` folder.

- **Windows** `%USERPROFILE%\Autodesk\Bifrost\Compounds`
- **macOS and Linux** `~/Autodesk/Bifrost/Compounds`

**Using a custom location?** Add the full path to `DS_Compounds/bifrost_lib_config.json` to `BIFROST_LIB_CONFIG_FILES` in either `Maya.env` or the active `bifrost.mod`. Restart Maya. [Maya.env instructions](https://help.autodesk.com/cloudhelp/2027/ENU/Maya-EnvVar/files/GUID-8EFB1AC1-ED7D-4099-9EEE-624097872C04.htm) · [bifrost.mod example](https://forums.autodesk.com/t5/bifrost-forum/mjcg-compounds/m-p/8946421/highlight/true)

**Quit and restart Maya.** Then open the [demo scene](#bifrost-graph-connector-and-ds-compounds-demo).

## Install Bifrost Graph Connector

1. In Maya, select the shelf you want, such as **Custom**.
2. Drag [connector/install.mel](connector/install.mel) from the extracted folder onto the **viewport**.
3. Open the shelf gear menu, choose **Shelf Editor**, and click **Save All Shelves**.
4. Click the new Maya node icon to open **Bifrost Graph Connector**.

### Install it manually

1. In a **MEL** tab of Maya’s Script Editor, run `internalVar -userScriptDir;`. Copy [bifrost_compound_connector.py](connector/bifrost_compound_connector.py) into the folder Maya prints. Create the folder if needed.
2. Select your shelf. In a **Python** tab of the Script Editor, select these two lines and choose **File → Save Script to Shelf**. Name the button **Bifrost Graph Connector**.

   ```python
   import bifrost_compound_connector
   bifrost_compound_connector.show()
   ```

3. Right-click the button and choose **Edit**. On the **Shelves** tab, click the Maya icon beside **Icon Name** and choose `dagNode.svg`. Clear **Icon Label** and click **Save All Shelves**.

To update an existing copy, close Maya, back up the installed Python file and replace it with the new one. The same button will open the update.

<a id="camera-projection-demo"></a>
<a id="demo-scene"></a>

## Bifrost Graph Connector and DS Compounds demo

Explore all nine DS compounds in `compoundsDemo`. Install DS Compounds, restart Maya and use **File → Open Scene** to open the [demo scene](DS_Compounds/graphs/BGC_and_DSC_1_demo/BGC_and_DSC_1_demo.ma). Keep the [USD stage](DS_Compounds/graphs/BGC_and_DSC_1_demo/camera_demo.usda) and [lettering texture](DS_Compounds/graphs/BGC_and_DSC_1_demo/usd_lettering.png) beside it.

The demo starts with the 35 mm Maya camera. To try a USD camera in Make Connections, browse to the adjacent [picker_camera.usda](DS_Compounds/graphs/BGC_and_DSC_1_demo/picker_camera.usda) and select `/Rig/PickerCamera`.

To try a cache, use **Select… → File…** on the mesh row feeding `get_mesh_structure1` and choose the [animated Alembic cube](DS_Compounds/graphs/BGC_and_DSC_1_demo/animated_cube.abc). Scrub frames 1–49. The mesh input reads the cube. Importing the cache into Maya also shows the black `.abc` lettering curves.

| Compound                                                                                        | What it does                                                                                  |
| ----------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| [`create_camera_image_plane`](DS_Compounds/docs/ENU/create_camera_image_plane.md)               | Creates a projection surface that matches a perspective camera’s frame.                       |
| [`project_point_onto_plane`](DS_Compounds/docs/ENU/project_point_onto_plane.md)                 | Projects a point onto a plane along a ray from a chosen center.                               |
| [`find_cam_viewed_segs_intrsct_pts`](DS_Compounds/docs/ENU/find_cam_viewed_segs_intrsct_pts.md) | Finds the point on each 3D segment where the two appear to cross in camera view.              |
| [`switch_camera_attributes_if_usd`](DS_Compounds/docs/ENU/switch_camera_attributes_if_usd.md)   | Reads camera attributes from USD, with a wired Maya value as the fallback for each attribute. |
| [`sequence_2D_array`](DS_Compounds/docs/ENU/sequence_2D_array.md)                               | Builds a 2D array by repeating a numeric sequence in each row.                                |
| [`sequence_3D_array`](DS_Compounds/docs/ENU/sequence_3D_array.md)                               | Builds layers of rows, each containing the same numeric sequence.                             |
| [`remove_element_from_array`](DS_Compounds/docs/ENU/remove_element_from_array.md)               | Removes an element by index and returns both the element and the shortened array.             |
| [`sort_array_by_multi_keys`](DS_Compounds/docs/ENU/sort_array_by_multi_keys.md)                 | Sorts an array by up to three keys.                                                           |
| [`ds_write_ports`](DS_Compounds/docs/ENU/ds_write_ports.md)                                     | Writes values from graph ports to a text file for inspection.                                 |

In **Define Mapping Presets**, drop the graph to select targets with ready source mappings. To see additional nodes, click **Show All Targets** at the right of the **Target Compounds or Nodes** heading. In **Make Connections**, pick a camera under `/Rig`, meshes under `/Props`, or `/Render/DemoSettings` for 2048 × 858 resolution. If **DemoUSD** is empty, set **DemoUSDShape → File Path** to the adjacent `camera_demo.usda`.

To reuse the setup, copy **compoundsDemo**, **dev_cam**, the **primitives** group and **DemoUSD** together from the Outliner and paste them into your scene.

## DreamSpace Labs

Tools by Anthony Colombo. DreamSpace Labs is the public tools and demonstration brand of DreamSpace Enterprises, LLC. The connector, compounds, documentation and demo are available under the [MIT License](LICENSE). [Walkthroughs on YouTube](https://www.youtube.com/@DreamSpaceLabs)
