# `remove_element_from_array`

Removes one element from an array and returns both the shortened array and the removed element. Supply a nonempty array and a valid index.

## Inputs

### `array`
The array to remove an element from. Any element type is accepted; the default is an empty array.

### `index_to_remove`
The zero-based index of the element to remove (`long`, default 0). For an array of four elements, valid indices are 0 through 3.

## Outputs

### `out_array`
A copy of `array` without the element at `index_to_remove`. Its size is one less than the input size.

### `removed_element`
The element that was removed, so it can be reused downstream without a separate lookup.
