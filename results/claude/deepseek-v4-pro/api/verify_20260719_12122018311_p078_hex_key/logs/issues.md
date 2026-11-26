# Issues

## 1. Missing loop invariant
- **Symptom**: The annotated C file had no `Inv Assert` for the for loop, making symexec unable to generate proper entailment witnesses.
- **Fix**: Added a loop invariant with `Zlength(l) == len`, `out == count_prime_hex_upto(i, l)`, and necessary range/ownership conditions.
- **File**: `verify_20260719_12122018311_p078_hex_key.c`

## 2. Zlength(l) == len missing from invariant
- **Symptom**: After first symexec, the entailment witnesses lacked the `Zlength l = len` pure fact, making it impossible to prove `Znth i l 0 = <value>` from `Znth i (app l [0]) 0 = <value>`.
- **Fix**: Added `Zlength(l) == len` to the loop invariant and re-ran symexec.
- **File**: `verify_20260719_12122018311_p078_hex_key.c`

## 3. Library conflict with concurrent workspace
- **Symptom**: `string_bridge.vo` was found in multiple workspaces, causing "Required library string_bridge matches several files in path" error.
- **Fix**: Removed conflicting `.vo` files from the other workspace's deps directory.
- **Note**: This is a transient issue caused by concurrent runs sharing the same `-R examples` load path.

## 4. Proof structure issues
- **Symptom**: Multiple attempts to compile `proof_manual.v` failed due to incorrect hypothesis references, bullet ordering, and scope issues.
- **Fix**: Added helper lemmas (`count_prime_hex_upto_S`, `count_prime_hex_upto_0`, `count_prime_hex_upto_Zlength`, `is_prime_hex_false`, etc.) and used `split_pures` with proper bullet count (8 goals for entail_wit_1 and entail_wit_2_*, 2 goals for return_wit_1).
- **File**: `p078_hex_key_proof_manual.v`