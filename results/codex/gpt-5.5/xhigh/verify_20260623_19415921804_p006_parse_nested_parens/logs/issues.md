# Issues

- Symexec initially failed on a post-loop assertion with `Cannot unify types (r -> r) and Z` at the added `paren_step_*` assertion. Resolved by replacing the post-body step assertion with direct prefix-state facts at `i + 1` and removing unused `paren_step_*` externs.
- Symexec then failed at return cleanup with `Fail to Remove Memory Permission of i`. Resolved by adding final-assert bindings for live locals `i`, `in_group`, `level`, and `max_level`.
- The generated goal initially failed official `coqc` because `ascii_range` was not imported. Resolved by adding `/*@ Import Coq Require Import string_bridge */` to the C annotation and rerunning symexec.
- Manual VCs required 11 witness proofs. Resolved in `p006_parse_nested_parens_proof_manual.v` without top-level helper lemmas, definitions, axioms, or `Admitted`.

Reference cases used: `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/chars.c`.
