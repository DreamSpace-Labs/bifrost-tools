# `sequence_2D_array`

Generates a two-dimensional array: `dimension_1_size` rows, each holding the sequence that starts at `start` and increments by `step` for `dimension_2_size` elements.

To create an empty typed 2D array, set `dimension_1_size` to the number of rows you need, leave `dimension_2_size`, `start`, and `step` at their zero defaults, and set only the value type of `start` and `step` (right-click, Set Value Type...). The result is `dimension_1_size` empty rows, ready for per-row accumulation.

## Inputs

### `dimension_1_size`

Number of rows, the first-dimension size (`long`, default 0).

### `dimension_2_size`

Number of elements in every row, the second-dimension size (`long`, default 0). Leave at 0 for empty rows.

### `start`

First value of each row's sequence (default 0). **The value types of `start` and `step` set the element type of the result. If they differ, Bifrost promotes to the broader type: `uchar` with `long` yields a `long` array, `float` with `long` yields `double`.**

### `step`

Increment between elements in a row (default 0). **Must carry the same value type as `start`, or the broader type wins.**

## Outputs

### `sequence`

The resulting `array<array<T>>`, where `T` is the type of `start` and `step`. While `dimension_2_size` is 0, this is `dimension_1_size` empty rows.
