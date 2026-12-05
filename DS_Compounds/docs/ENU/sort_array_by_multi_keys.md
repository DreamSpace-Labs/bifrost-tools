# `sort_array_by_multi_keys`

Sorts an array by up to three parallel key arrays, like a multi-column sort: `first_sort_by` is the primary key, `second_sort_by` breaks ties between equal first keys, and `third_sort_by` breaks remaining ties. Each key level has its own ascending or descending toggle.

Supply one key per element for each level you use. An empty key array skips that level. Elements tied across all supplied keys keep their input order, including when a level sorts in descending order. Leaving all three empty preserves the entire input order.

## Inputs

### `array`

The array to sort.

### `first_sort_by`

Primary sort keys, one per element of `array`.

### `is_first_descending`

Sorts the primary level in descending order when true (`bool`, default false).

### `second_sort_by`

Secondary sort keys used to order elements whose primary keys are equal.

### `is_second_descending`

Sorts the secondary level in descending order when true (`bool`, default false).

### `third_sort_by`

Tertiary sort keys used to order elements whose primary and secondary keys are equal.

### `is_third_descending`

Sorts the tertiary level in descending order when true (`bool`, default false).

## Outputs

### `sorted`

The reordered copy of `array`.
