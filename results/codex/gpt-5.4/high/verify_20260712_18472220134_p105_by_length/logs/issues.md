## contract_program_mismatch_blocker

- Failing gate: `goal_check` compile after generated files and empty manual proof.
- First concrete failing witness: `proof_of_by_length_entail_wit_1`.
- Active C path: `QCP_examples/CAV/verify_20260712_18472220134_p105_by_length/verify_20260712_18472220134_p105_by_length.c`
- Active Coq path: `SeparationLogic/examples/CAV/verify_20260712_18472220134_p105_by_length`
- Read-only deps path: `SeparationLogic/examples/CAV/verify_20260712_18472220134_p105_by_length/deps/p105_by_length.v`

### What was completed

- Added loop annotations so symexec reaches end of `by_length`.
- Regenerated:
  - `p105_by_length_goal.v`
  - `p105_by_length_proof_auto.v`
  - `p105_by_length_proof_manual.v`
  - `p105_by_length_goal_check.v`
- Dependency-ordered compile result:
  - `deps/p105_by_length.v`: passed
  - `p105_by_length_goal.v`: passed
  - `p105_by_length_proof_auto.v`: passed
  - `p105_by_length_proof_manual.v`: passed as empty file
  - `p105_by_length_goal_check.v`: failed because required manual witness proofs are missing

### Blocking diagnosis

The blocker is in the read-only contract-side heap spec for digit literals.

- `all_digit_literals_105` is defined as only `[one_literal_105]` at `deps/p105_by_length.v:139-140`.
- `digit_literals_heap_105` simultaneously requires:
  - nine separate `string_lib.store_string (digit_ptr_105 LM d) (digit_payload_105 d)` resources for digits `1..9`
  - and only `GlobalStrings_missing LM all_digit_literals_105` at `deps/p105_by_length.v:185-195`

The first manual entailment witness generated from the verified program state is exactly the point where this mismatch appears:

- available resources before the entailment are `GlobalStrings LitMap` plus the nine stack locals `one` ... `nine` storing literal addresses
- required post-state resource is `digit_literals_heap_105 LitMap`

Under QCP's linear string/global-string resource model, deriving nine independent literal string heaps from `GlobalStrings` requires splitting literal resources out of the global-string assertion. But the read-only target heap keeps `GlobalStrings_missing` parameterized by only `[one_literal_105]`, not by the full digit literal set that the heap resource simultaneously exposes. This is the contract-side inconsistency that prevents discharging `by_length_entail_wit_1`.

### Why this cannot be fixed inside Verify

- The conflicting definitions are in the read-only staged deps file, not in editable case-local annotation/proof files.
- The user instruction explicitly forbids modifying `deps/`.
- The failure is not caused by missing loop annotations or missing Rocq proof search; it is caused by the read-only contract/formal spec footprint for digit literals.

### Required upstream decision

The contract/formal spec needs to be corrected upstream, most likely by repairing the digit-literal global-string footprint in `deps/p105_by_length.v` so that the `GlobalStrings_missing` suffix is consistent with the literal heaps the contract asks for.

Final Result: Fail
