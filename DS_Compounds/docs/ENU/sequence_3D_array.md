# `sequence_3D_array`

Generates a three-dimensional array: `dimension_1_size` entries, each holding `dimension_2_size` rows, each row the sequence that starts at `start` and increments by `step` for `dimension_3_size` elements.

To create an empty typed 3D array, set `dimension_1_size` to the number of entries you need, leave the remaining ports at their zero defaults, and set only the value type of `start` and `step` (right-click, Set Value Type...). The result is `dimension_1_size` empty entries, ready for accumulation.

## Inputs

### `dimension_1_size`

Number of top-level entries, the first-dimension size (`long`, default 0).

### `dimension_2_size`

Number of rows in every entry, the second-dimension size (`long`, default 0). Leave at 0 for empty entries.

### `dimension_3_size`

Number of elements in every row, the third-dimension size (`long`, default 0).

### `start`

First value of each row's sequence (default 0). **The value types of `start` and `step` set the element type of the result. If they differ, Bifrost promotes to the broader type: `uchar` with `long` yields a `long` array, `float` with `long` yields `double`.**

### `step`

Increment between elements in a row (default 0). **Must carry the same value type as `start`, or the broader type wins.**

## Outputs

### `sequence`

The resulting `array<array<array<T>>>`, where `T` is the type of `start` and `step`. While `dimension_2_size` is 0, this is `dimension_1_size` empty entries.
