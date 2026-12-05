# `project_point_onto_plane`

Projects a point onto a plane along the ray from `projection_center` through `point_position`. For a camera projection, use the camera position as the center and a point and normal from the camera image plane.

The compound returns the original point when the intersection is behind the center or fails its near-zero test. The test depends on the magnitudes of the input vectors, so a very close forward intersection can also be rejected.

## Inputs

### `point_position`

The 3D point to project.

### `projection_center`

The center of projection the sight line starts from, such as a camera position.

### `plane_normal`

A nonzero normal of the target plane.

### `plane_point`

Any point lying on the target plane, fixing the plane's position in space.

## Outputs

### `projected_point`

The intersection of the sight line with the plane. When `is_parallel` is true, this is the unprojected `point_position` instead.

### `is_parallel`

True when the compound rejects the projection and passes through `point_position` (`bool`).

### `point_position_pass`

Pass-through of `point_position`, for convenient chaining.

### `plane_point_pass`

Pass-through of `plane_point`, for convenient chaining.
