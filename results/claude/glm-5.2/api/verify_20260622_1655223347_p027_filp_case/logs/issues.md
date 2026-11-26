# Issues Report

## Verification Summary

- **Case**: p027_filp_case (case-flip string transformation)
- **Status**: PASSED
- **Description**: Verifies a C function that flips lowercase characters to uppercase and vice versa in a string.

## Issues Found and Resolved

### 1. Missing Loop Invariant [RESOLVED]
- **File**: `verify_20260622_1655223347_p027_filp_case.c`
- **Issue**: The `for` loop at line 55 had no `Inv Assert`, causing symexec to fail with "Lack of assertions in some paths for the loop!"
- **Resolution**: Added a `Inv Assert` loop invariant with:
  - Bounds: `0 <= i && i <= n`
  - Element-wise correctness: `forall k, 0 <= k < i => Znth(k, out0, 0) == flip_char(Znth(k, l, 0))`
  - Spatial resources: input string unchanged, output partially written

### 2. Manual Proof Obligations [RESOLVED]
- **File**: `p027_filp_case_proof_manual.v`
- **Obligations**: 7 manual VCs proved:
  - `entail_wit_1`: Loop entry (initialization of invariant with nil output)
  - `entail_wit_2_1` through `2_5`: Loop body (5 branch cases for character types)
  - `return_wit_1`: Return (connecting flip_char to problem_27_spec)
- **Helper lemmas**: 11 helper lemmas proving character case-flipping properties

## Key Observations
- The `char_range` constraint ensures all characters are in [0, 127], enabling signed 8-bit reasoning
- `signed_last_nbits(z, 8) = z` for all z in valid ASCII range
- `flip_char` correctly maps Z-level characters as specified
- The main proof challenge was the return witness connecting low-level flip_char to the ascii-level problem_27_spec

## No Contract-Program Mismatch
- The original contract semantics are preserved
- The implementation correctly satisfies the specification
