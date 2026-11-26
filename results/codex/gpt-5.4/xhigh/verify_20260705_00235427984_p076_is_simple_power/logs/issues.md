# Issues

- Symexec attempt 1 failed on `verify_20260705_00235427984_p076_is_simple_power.c:28` with `Lack of assertions in some paths for the loop`.
  Resolution: added a loop `Inv Assert` that keeps `x/n` bridged to `@pre`, preserves the original range/overflow facts, and tracks the math invariant with `sp_inv(x@pre, n@pre, count, p)`.

- After the first successful symexec, `p076_is_simple_power_proof_manual.v` remained empty because a zero-byte placeholder already existed and symexec printed `manual proof file not updated`.
  Resolution: backed up the current target `.v` files under the active case `.tmp/`, removed the empty manual file, and reran symexec to regenerate the manual skeleton.

- Manual proof phase produced 6 admitted witnesses:
  `p076_is_simple_power_safety_wit_5`,
  `p076_is_simple_power_entail_wit_1`,
  `p076_is_simple_power_entail_wit_2`,
  `p076_is_simple_power_return_wit_1`,
  `p076_is_simple_power_return_wit_2`,
  `p076_is_simple_power_return_wit_3`.
  Resolution: discharged all 6 in `p076_is_simple_power_proof_manual.v` with direct arithmetic/power reasoning; no case-local lib, helper lemma migration, or contract change was needed.

- Scratch proving briefly stalled on `return_wit_2` before a clean compile-verified handoff.
  Resolution: resumed the proving round on the existing scratch manual, fixed the remaining `Z.pow` proof issues, and only then copied the compile-verified witness proofs back into the formal manual.

- Cleanup limitation: all case-owned `.tmp` files/backups and all `.aux` files were removed, but `logs/.tmp/.agents` and `logs/.tmp/.codex` remained as busy read-only sandbox mount points and could not be deleted from this session.
  Resolution: removed every deletable file under `logs/.tmp` and left only those occupied mount directories.

- Official examples/docs actually used for this case:
  `QCP_examples/QCP_demos_LLM/sum.c`
  `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
  `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  `tutorial/T3-assertion-and-invariant.md`
  `.agents/skills/annotation-filling/docs/annotation-rules.md`
  `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/final-check/docs/coq-compilation.md`

Final Result: Success
