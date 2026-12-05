# `switch_camera_attributes_if_usd`

Returns fourteen camera values. With `switch_if_USD` enabled, each successful USD read supplies its value and each failed read falls back to its Maya input. Wire a Maya camera’s attributes to the `cam_*` inputs. For USD, supply an open `usd_cam_stage`, a camera path in `usd_cam_prim`, and a `usd_time_code`. Camera position follows the selected world matrix. For Maya fallback, supply the matching inverse matrix as well.

Each USD read controls only its own results, so one failed read does not switch the whole camera to Maya. An unauthored attribute can return its USD schema fallback, which counts as a successful read; a successful zero value also stays on USD. The compound reads camera values without opening files, authoring stage changes, or creating a Maya or renderer camera. It requires Bifrost's USD pack.

Note: USD camera values are interpreted on a centimeter stage (`metersPerUnit` 0.01) and a centimeter Maya scene with the same up axis. Other units and up axes are not converted. The transform restrictions are described under `world_matrix`.

## Inputs

The defaults below apply to unwired compound inputs. Connect the Maya camera attributes to use the values from your scene.

### `switch_if_USD`

Enable USD camera reads (default on). Turn this off to use the supplied Maya camera values.

### `usd_time_code`

The USD time code used for every camera attribute and transform read (`float`, default 1). Fractional time codes are accepted. It follows playback only when driven by an external time source; the caller supplies any timeline-to-USD rate conversion or offset. It does not resample the Maya camera inputs.

### `usd_cam_stage`

The already-open stage holding the USD camera (`BifrostUsd::Stage`), for example the `stage` output of `open_usd_stage`. The compound reads the supplied stage without changing it. An unconnected or invalid stage makes the USD reads fail, selecting their Maya fallbacks.

### `usd_cam_prim`

The camera prim's path on the stage (`string`, default empty), for example `/World/rig/cam`. Supply an absolute camera path for an explicit selection. A missing prim causes read failures. Empty and relative paths retain the stage's path-resolution context: an empty path resolves to the last-modified prim, or `/` when that context is empty. **Clearing this path alone does not guarantee Maya fallback.** Turn off `switch_if_USD` to select the Maya inputs. The caller is responsible for selecting a Camera prim; this compound does not enforce its schema.

### `cam_wrld_mtx`

The Maya camera's world matrix (`Math::float4x4`), used when the USD camera prim's transform read fails. It also determines `camera_position` on that fallback path. Supply it explicitly; the unconnected matrix is zero. Supply `cam_wrld_invrs_mtx` from the same camera and sample.

### `cam_wrld_invrs_mtx`

The Maya camera's world inverse matrix (`Math::float4x4`), matching `cam_wrld_mtx` at the same sample. Used for `world_inverse_matrix` when the camera transform falls back to Maya and the selected world matrix has a nonzero determinant. The compound does not reconstruct the inverse on the Maya path. Its unconnected value is a zero matrix.

### `cam_focal_length`

The Maya camera's focal length, in millimeters (`float`, default 35). Used for `focal_length` when the USD read fails.

### `cam_film_aperture_h`

The Maya camera's horizontal film aperture, in inches (`float`, default 1.5; Maya's `horizontalFilmAperture`). Used for `film_aperture_h` when the USD read fails.

### `cam_film_aperture_v`

The Maya camera's vertical film aperture, in inches (`float`, default 1; Maya's `verticalFilmAperture`). Used for `film_aperture_v` when the USD read fails.

### `cam_film_offset_h`

The Maya camera's horizontal film offset, in inches (`float`, default 0; Maya's `horizontalFilmOffset`). Used for `film_offset_h` when the USD read fails.

### `cam_film_offset_v`

The Maya camera's vertical film offset, in inches (`float`, default 0; Maya's `verticalFilmOffset`). Used for `film_offset_v` when the USD read fails.

### `cam_near_clip_plane`

The Maya camera's near clip distance, in centimeters (`float`, default 0.1). Used for `near_clip` when the USD clipping range read fails.

### `cam_far_clip_plane`

The Maya camera's far clip distance, in centimeters (`float`, default 10000). Used for `far_clip` when the USD clipping range read fails.

### `cam_focus_distance`

The Maya camera's focus distance, in centimeters (`float`, default 5). Used for `focus_distance` when the USD read fails.

### `cam_f_stop`

The Maya camera's f-stop (`float`, default 5.6). Used for `f_stop` when the USD read fails.

### `cam_orthographic`

Whether the Maya camera is orthographic (`bool`, default off). Used for `orthographic` when the USD projection read fails.

### `cam_orthographic_width`

The Maya camera's orthographic width, in centimeters (`float`, default 30). Used for `orthographic_width` when the USD horizontal aperture read fails.

## Outputs

### `camera_position`

The selected camera's world-space origin in centimeters (`Math::float3`), obtained by transforming the origin with `world_matrix`. It follows the USD transform when that read succeeds and the supplied Maya world matrix when it fails.

### `world_matrix`

The camera's world transform (`Math::float4x4`): composed from the USD camera prim and its ancestors at `usd_time_code`, or `cam_wrld_mtx` when the camera prim's transform read fails. A failed ancestor transform read is skipped while traversal continues. USD transforms must be compatible with `XformCommonAPI` (translate, rotate, scale and pivot), without `resetXformStack`. At most six levels are composed: the camera and five ancestors; transforms above them are ignored. Arbitrary transform stacks are outside this supported domain.

### `world_inverse_matrix`

The inverse of the selected world transform (`Math::float4x4`). On successful USD camera transform reading, it is calculated from `world_matrix`; on Maya fallback, it is the supplied `cam_wrld_invrs_mtx`. **An exactly zero determinant in the selected world matrix returns a zero matrix on either path.** No near-singular threshold or regularization is applied.

### `focal_length`

The focal length, in millimeters (`float`): USD `focalLength`, or `cam_focal_length` when the read fails.

### `film_aperture_h`

The horizontal film aperture, in inches (`float`): USD `horizontalAperture` divided by 25.4, or `cam_film_aperture_h`. It switches together with `orthographic_width`.

### `film_aperture_v`

The vertical film aperture, in inches (`float`): USD `verticalAperture` divided by 25.4, or `cam_film_aperture_v`. Its read switches independently of the horizontal aperture.

### `film_offset_h`

The horizontal film offset, in inches (`float`): USD `horizontalApertureOffset` divided by 25.4, or `cam_film_offset_h`.

### `film_offset_v`

The vertical film offset, in inches (`float`): USD `verticalApertureOffset` divided by 25.4, or `cam_film_offset_v`. Its read switches independently of the horizontal offset.

### `near_clip`

The near clip distance, in centimeters (`float`): the first value of USD `clippingRange`, or `cam_near_clip_plane`. Both clip outputs come from the same read, so they switch together.

### `far_clip`

The far clip distance, in centimeters (`float`): the second value of USD `clippingRange`, or `cam_far_clip_plane`.

### `focus_distance`

The focus distance, in centimeters (`float`): USD `focusDistance`, or `cam_focus_distance`.

### `f_stop`

The lens f-number (`float`): USD `fStop`, or `cam_f_stop`.

### `orthographic`

Whether the camera is orthographic (`bool`): on when a successful USD `projection` read returns `orthographic`, and off for any other successfully read value. Uses `cam_orthographic` when the read fails.

### `orthographic_width`

The orthographic width, in centimeters (`float`): USD `horizontalAperture` divided by 10, or `cam_orthographic_width`. It switches together with `film_aperture_h` and is meaningful only for an orthographic camera.
