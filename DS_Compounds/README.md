# DS Compounds 1.1.2.1

Nine Bifrost compounds by Anthony Colombo, published by DreamSpace Labs. The demo includes a Maya scene with embedded Bifrost graphs and a USD stage with a blue cube, a gold diamond and 35 mm and 70 mm cameras under `/Rig`.

## Install in Maya

Copy this entire `DS_Compounds` folder, including `bifrost_lib_config.json`, into your personal compounds directory. Create the directory if needed.

- **Windows** — `%USERPROFILE%\Autodesk\Bifrost\Compounds`
- **macOS and Linux** `~/Autodesk/Bifrost/Compounds`

Restart Maya and choose **File → Open Scene** to open `BGC_and_DSC_1_demo.ma`. The working graph is `compoundsDemo`. The stage’s default render settings at `/Render/DemoSettings` specify 2048 × 858. Keep `camera_demo.usda` and `usd_lettering.png` beside the scene. If **DemoUSD** is empty, set **DemoUSDShape → File Path** to the adjacent `camera_demo.usda`. [Maya scene](graphs/BGC_and_DSC_1_demo/BGC_and_DSC_1_demo.ma) · [USD stage](graphs/BGC_and_DSC_1_demo/camera_demo.usda)

The demo starts with the 35 mm Maya camera. To try a USD camera in Make Connections, browse to the adjacent [picker_camera.usda](graphs/BGC_and_DSC_1_demo/picker_camera.usda) and select `/Rig/PickerCamera`.

To try a mesh cache in Bifrost Graph Connector, choose **Select… → File…** on the mesh row for `get_mesh_structure1` and pick the [animated cube](graphs/BGC_and_DSC_1_demo/animated_cube.abc). Scrub frames 1–49. Importing the cache into Maya also shows the lettering curves.

## Compound help

- **Camera and projection** — [Create an image plane](docs/ENU/create_camera_image_plane.md), [project a point onto a plane](docs/ENU/project_point_onto_plane.md) and [find apparent segment intersections](docs/ENU/find_cam_viewed_segs_intrsct_pts.md).
- **USD** — [Switch between Maya and USD camera attributes](docs/ENU/switch_camera_attributes_if_usd.md).
- **Arrays** — Generate a [2D sequence](docs/ENU/sequence_2D_array.md) or [3D sequence](docs/ENU/sequence_3D_array.md), [remove an element](docs/ENU/remove_element_from_array.md) or [sort by up to three keys](docs/ENU/sort_array_by_multi_keys.md).
- **Diagnostics** — [Write port values to a file](docs/ENU/ds_write_ports.md).

Graphs saved with DS 1.1.1 can still use the former `DS::Array::find_cam_viewed_segs_intrsct_pts` name. Bifrost migrates it to `DS::Geometry::find_cam_viewed_segs_intrsct_pts` when loading the graph. The compound keeps its nine public ports and computes the intersection in double precision.

For custom install locations, the separate Bifrost Graph Connector download and the full walkthrough, see [DreamSpace Labs Bifrost Tools](https://github.com/DreamSpace-Labs/bifrost-tools). This pack is distributed under the [MIT License](LICENSE).
