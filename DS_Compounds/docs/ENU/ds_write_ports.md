# `ds_write_ports`

Writes values from up to 40 auto ports to a text file and can also save a Bifrost object file (BOB). To run the writer, connect `out_object` to an evaluated output or enable the diagnostic (D) flag.

Supported inputs are `bool`, `string`, signed and unsigned integers (`char`/`uchar`, `short`/`ushort`, `int`/`uint`, `long`/`ulong`), `float`, `double`, 2–4 component float/double vectors, `Math::uchar3`, and float/double matrices of every 2–4 row by 2–4 column size, including 1D–3D arrays of these types. Booleans write as `1` or `0`, vectors as numeric arrays, and matrices as arrays of columns. Unsupported types or mismatched array dimensions produce `(unsupported)` in the value/1D groups and `null` in the 2D/3D groups.

## Inputs

### `write_if_true`

Enables file writing (`bool`, default true). For example, connect the result of a frame comparison to write only on that frame.

### `object`

Object whose properties are included in the text dump (`Object`, default empty). The writer adds the formatted diagnostic values under the `ports` property for the dump.

### `stack_nested_arrays`

Writes each nested array on its own line with its own element count (`bool`, default true). When off, nested arrays stay on one line and only the outer array is counted.

### `float_precision`

Precision value to use when converting a float to string (`float`, default `1e+06`).

### `text_filename`

Text file name or path (`string`, default blank). A bare name such as `capture` writes `capture.txt` in Bifrost’s temporary folder. The writer appends `.txt` unless the name already ends in `.txt`.

### `write_bob_file`

Also saves a BOB file when `write_if_true` is on (`bool`, default false).

### `bob_filename`

Absolute path of the Bob file (`string`). An existing file is overwritten and missing folders are created. A blank path raises an absolute-path error when the Bob file is written.

### `bob_properties`

Space-separated property names to store in the BOB file (`string`). Leave blank or use `*` to keep all properties. Include `ports` in a filter to keep the diagnostic values.

### `auto_0_01` – `auto_0_12` (Value or 1D Array 1st)

Accept supported single values or 1D arrays, each exported under its exact port name.

### `auto_1_01` – `auto_1_12` (Value or 1D Array 2nd)

Accept supported single values or 1D arrays, each exported under its exact port name.

### `auto_2D_01` – `auto_2D_10` (2D Array)

Accept supported 2D arrays, each exported under its exact port name.

### `auto_3D_01` – `auto_3D_06` (3D Array)

Accept supported 3D arrays, each exported under its exact port name.

## Outputs

### `out_object`

The input object with `capture_path` set to the text file’s full path, or to an empty string when writing is off. Text-only output adds `capture_path` to the returned object. When both write switches are on, the returned object also carries the diagnostic `ports` property, regardless of the BOB filter. The writer adds `capture_path` after saving the file.
