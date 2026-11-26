No remaining verification issues.

Resolved during this run:
- Strengthened the 3rd and 4th loop invariants in the annotated C so the second-order scan preserves the first-order failure facts needed by `return_wit_1` and `return_wit_2`.
- Added case helper library `p119_match_parens_lib.v` with proved scan/balance lemmas, and kept `p119_match_parens_proof_manual.v` helper-free.
- Reproved all manual witnesses, including `return_wit_1` through `return_wit_4`.

Final checks passed:
- `linux-binary/symexec ... verify_20260709_23172716646_p119_match_parens.c`
- `coqc` for `deps/string_bridge.v`
- `coqc` for `deps/p119_match_parens.v`
- `coqc` for `p119_match_parens_lib.v`
- `coqc` for `p119_match_parens_goal.v`
- `coqc` for `p119_match_parens_proof_auto.v`
- `coqc` for `p119_match_parens_proof_manual.v`
- `coqc` for `p119_match_parens_goal_check.v`

Structure audit:
- `p119_match_parens_proof_manual.v`: no `Admitted`, no extra `Axiom`, only witness lemmas.
- `p119_match_parens_lib.v`: no `Admitted`, no extra `Axiom`.
