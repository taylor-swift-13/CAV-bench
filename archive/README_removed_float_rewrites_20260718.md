# Archived floating-point rewrites

These cases were removed from the active 2.0.4 benchmark on 2026-07-18 after
comparison with `QCP_examples/humaneval/c_files/C_N.c` showed that benchmark
construction had replaced a floating-point or heterogeneous numeric interface
with an integer, rational, flag, or scaled-output encoding.

Archived cases:

- `p002_truncate_number`
- `p022_filter_integers`
- `p030_get_positive`
- `p035_max_element`
- `p045_triangle_area`
- `p057_monotonic`
- `p062_derivative`
- `p071_triangle_area`
- `p092_any_int`
- `p099_closest_integer`
- `p133_sum_squares`
- `p151_double_the_difference`
- `p157_right_angle_triangle`

The archive preserves paths relative to the CAV-Bench repository, including
raw/input artifacts, ground truth, experiment results, and runtime workspaces.
