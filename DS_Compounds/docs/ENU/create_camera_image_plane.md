# `create_camera_image_plane`

Creates a rectangular projection surface for a perspective camera. Connect the camera’s world matrix, focal length, film apertures, and near clip distance. Use the mesh for picking, or multiply a size in rendered pixels by `pln_units_per_pixel` to get its height at the plane’s depth in scene units.

## Inputs

### `plane_XY_scale`

Scales the plane’s width and height about its center (`float`, default 1). At 1 it matches the resolution gate for the supplied camera settings. Larger values extend the mesh past the gate edges. This scale leaves `pln_units_per_pixel` unchanged.

### `plane_Z_offset`

Distance from the near clip plane in scene units (`float`, default 0.4). A positive offset moves the plane away from the eye. A negative offset moves it closer, with a minimum distance from the eye of 0.00001 scene units.

### `cam_wrld_mtx`

The camera's world matrix (`Math::float4x4`).

### `cam_focal_length`

The camera's focal length, in millimeters.

### `cam_near_clip_plane`

The camera's near clip distance, in scene units.

### `cam_film_aperture_h`

The camera's horizontal film aperture, in inches (Maya's `horizontalFilmAperture`).

### `cam_film_aperture_v`

The camera's vertical film aperture, in inches (Maya's `verticalFilmAperture`).

### `cam_lens_squeeze_ratio`

Scales the effective horizontal film aperture for an anamorphic lens (`float`, default 1, Maya’s `lensSqueezeRatio`). Film fit determines the resulting plane width and height.

### `cam_film_fit`

How the resolution gate fits the film gate (`int`, default 1), matching Maya’s `filmFit` attribute. Use 0 for Fill, 1 for Horizontal, 2 for Vertical, or 3 for Overscan. Values outside this range are clamped.

### `cam_film_offset_h`

The camera's horizontal film offset, in inches (`float`, default 0; Maya's `horizontalFilmOffset`). It slides the plane sideways within its own plane, as Maya shifts the rendered frame. `cam_lens_squeeze_ratio` scales it.

### `cam_film_offset_v`

The camera's vertical film offset, in inches (`float`, default 0; Maya's `verticalFilmOffset`). It slides the plane up or down within its own plane.

### `target_render_width`

The render width in pixels (`int`, default 1920). Connect Maya’s `defaultResolution.width`.

### `target_render_height`

The render height in pixels (`int`, default 1080). Connect Maya’s `defaultResolution.height`.

### `target_device_aspect_ratio`

The displayed frame width divided by its height (`float`, default 16:9). Connect Maya’s `defaultResolution.deviceAspectRatio`. A 1920 × 1080 square-pixel image and a 1440 × 1080 image displayed at 16:9 have the same camera gate. Invalid render dimensions or aspect ratios use 1920 × 1080 with square pixels.

## Outputs

### `img_pln`

A single-face quad mesh covering the camera's view at the plane's depth, in world space.

### `img_pln_accel`

A raycast accelerator built from `img_pln`, ready for `sample_raycast_accelerator`.

### `img_pln_corners`

The plane's four world-space corners (`array<Math::float3>`), ordered bottom-left, top-left, top-right, bottom-right as seen from the camera.

### `img_pln_centroid`

The center of the plane in world space (`Math::float3`). A film offset moves it off the camera's view axis.

### `img_pln_to_cam_dist`

The plane's depth as a camera-space Z coordinate (`float`). It is negative because the camera looks down its −Z axis.

### `pln_units_per_pixel`

The height of one rendered pixel at the plane’s depth, in scene units (`float`). It is the unscaled plane height divided by the resolved render height (1080 when using fallback settings).

### `cam_position`

The camera's position in world space, taken from `cam_wrld_mtx` (`Math::float3`), so unlike the camera's `translate` it includes any parent transforms.

### `cam_forward_dir`

The camera’s world-space viewing direction (`Math::float3`). It also gives the generated plane’s face-normal direction.

### `cam_up_dir`

The camera’s local up direction rotated into world space (`Math::float3`).

### `cam_right_dir`

The camera’s local right direction rotated into world space (`Math::float3`).
