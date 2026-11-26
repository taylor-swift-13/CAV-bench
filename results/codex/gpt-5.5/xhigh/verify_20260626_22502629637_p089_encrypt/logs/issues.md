# Issues

## Annotation

- Initial `symexec` failed at `verify_20260626_22502629637_p089_encrypt.c:51` with `Lack of assertions in some paths for the loop`.
- Resolution: added a predicate-first loop invariant for the encrypted output prefix and uninitialized output suffix using `CharArray::full` and `CharArray::undef_seg`, plus prefix-level `problem_89_spec` facts.
- Reference examples used: `QCP_examples/QCP_demos_LLM/chars.c`, `QCP_examples/QCP_demos_LLM/array_auto.c`, `QCP_examples/QCP_demos_LLM/kmp_rel.c`.

## Generated Goal Parse

- After formal symexec, `coqc p089_encrypt_goal.v` failed because `deps/p089_encrypt.v` opens `char_scope`, causing generated C identifier strings such as `"out"` to parse as character literals.
- Resolution: added `/*@ Import Coq Local Open Scope string_scope */` after importing `p089_encrypt`.

## Manual Proof

- `goal_check.v` initially failed because seven witness proofs were missing from `p089_encrypt_proof_manual.v`.
- Resolution: added real manual proofs for `safety_wit_4`, `safety_wit_6`, `safety_wit_7`, `entail_wit_1`, `entail_wit_2`, `entail_wit_3`, and `entail_wit_5`.
- The final manual file has no `Admitted`, no `Axiom`, and no top-level helper lemmas.

Final Result: Success
