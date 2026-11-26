# Verification Issues: p005_intersperse

## Resolved Issues

### 1. Loop invariant missing `@pre` bridge for `delimeter`
- **Location:** `verify_20260612_22550410292_p005_intersperse.c`, loop invariant
- **Symptom:** Symbolic execution failed with `Assign Exec fail` at `p005_intersperse.c:31:8` when assigning `out[k] = delimeter`.
- **Root cause:** The loop invariant did not relate the local `delimeter` to `delimeter@pre`, so the symbolic executor lost the permission/knowledge needed to write the delimiter value through `out[k]`.
- **Fix:** Added `delimeter == delimeter@pre` to the loop invariant.

## Open Issues

None.
