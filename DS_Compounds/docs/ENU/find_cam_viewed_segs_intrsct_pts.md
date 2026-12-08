# `find_cam_viewed_segs_intrsct_pts`

Finds where two 3D segments cross in perspective when viewed from a camera position. The segments can lie at different depths. Use segments in front of the camera when you want a visible crossing.

Each segment and the camera position define a plane. The compound intersects each segment with the other segment’s plane using double-precision arithmetic. It returns the two points as `Math::float3`. The shared line of sight extends in both directions through the eye.

## Inputs

### `intrsct_t_epsilon`
Margin at each end of segment 1, in fractions of its length (`float`, default 1e-7). Segment 1 accepts parameters from `intrsct_t_epsilon` through `1 − intrsct_t_epsilon`. Segment 2 accepts 0 through 1, including its endpoints.

### `camera_postion`
The camera (eye) position the apparent intersection is evaluated from (`Math::float3`). Note the port name's spelling.

### `segment_1_endpoint_1`
First endpoint of segment 1 (`Math::float3`).

### `segment_1_endpoint_2`
Second endpoint of segment 1 (`Math::float3`).

### `segment_2_endpoint_1`
First endpoint of segment 2 (`Math::float3`).

### `segment_2_endpoint_2`
Second endpoint of segment 2 (`Math::float3`).

## Outputs

### `found`
True when the two planes pass the nonparallel test and both segment parameters fall in their accepted ranges (`bool`). Use the two point outputs only when this is true.

### `segment_1_intrsct_pt`
The point on segment 1 that lies on the shared line of sight (`Math::float3`).

### `segment_2_intrsct_pt`
The point on segment 2 that lies on the shared line of sight (`Math::float3`).
