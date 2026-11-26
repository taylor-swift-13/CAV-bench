# Issues — verify_20260711_18515431836_p049_modp

Target function: `modp(int n, int p)` computes `2^n mod p` by a loop `out = (out*2) % p`.

## Case summary

- Contract (unchanged): `Require problem_49_pre(n,p) && 0<=n<=INT_MAX && 2<=p && p*2<=INT_MAX`,
  `Ensure problem_49_spec(n@pre, p@pre, __return)`.
- Loop invariant (annotation, unchanged from staged C): `0 <= i <= n@pre && out == Zpow(2,i) % p@pre`.
- Only `p049_modp_proof_manual.v` was edited. The C annotation was NOT modified.

## Issue 1 — `Zpow` vs `Extern Coq (Zpow)` — no annotation change needed

- Symptom worry: the C declares `/*@ Extern Coq (Zpow: Z -> Z -> Z) */`, but no available Coq
  library defines a symbol named `Zpow` (grep over auxlibs/compcert_lib/stdlib/Common/examples
  found no `Definition/Notation Zpow`).
- Investigation: reference example `QCP_examples/Applications_human/LiteOS/GetSortLinkNextExpireTime.c`
  uses `Zpow(2,64)` with NO `Extern Coq` for it; its generated goal renders it as `2^64`.
  So `Zpow` is a QCP built-in annotation function that lowers to Coq `^` (`Z.pow`).
- Result: running symexec on the staged C produced `p049_modp_goal.v` where `Zpow(2,i)`
  correctly lowered to `2^i` (`Z.pow 2 i`), matching the deps spec `problem_49_spec` which uses
  `2 ^ n`. No annotation edit required; the redundant `Extern Coq (Zpow)` line is harmless.

## Issue 2 — `%` is `Z.rem` (truncated), not `Z.modulo`

- Symptom: first proof attempt used `Z.mod_pos_bound` / `Z.mul_mod_idemp_l` / `Z.mod_1_l`;
  `rewrite <- PreH4 in Hb` failed with `Found no subterm matching "2 ^ i % p_pre"`.
- Root cause: `SeparationLogic/IntLib.v:10` defines `Notation "x % y" := (Z.rem x y)`.
  The C `%` operator is modeled as `Z.rem` (C truncated remainder), while the deps
  `problem_49_spec` uses Coq `mod` (`Z.modulo`).
- Fix: use `Z.rem` lemmas throughout, and bridge to `Z.modulo` only in the return VC where the
  spec uses `mod`:
  - safety_wit_5: `Z.pow_nonneg` + `Z.rem_bound_pos` give `0 <= out < p_pre`, then `entailer!`
    (`out*2 <= p_pre*2 - 2 <= INT_MAX`, `INT_MIN <= 0 <= out*2`; INT_MIN/INT_MAX are literal
    notations so `lia` closes).
  - entail_wit_1: `Z.pow_0_r` then `Z.rem_1_l` (needs `1 < p_pre`).
  - entail_wit_2: `rewrite PreH4`, `Z.mul_rem_idemp_l`, `Z.pow_add_r`, `Z.pow_1_r`.
  - return_wit_1: `i = n_pre` by `lia` (from `i>=n_pre` and `i<=n_pre`), `subst`, then
    `Z.rem_mod_nonneg` (needs `0 <= 2^n_pre`, `0 < p_pre`) to bridge `Z.rem` → `Z.modulo`.

## Structure notes

- `_split_goal_*` lemmas are left as `Proof. Abort.` (QCP scaffolding, not part of the
  `VC_Correct` module type) — same idiom as `examples/QCP_demos_LLM/two_d_int_array_proof_manual.v`.
- The 4 module-required witnesses (`safety_wit_5`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`)
  are proved to `Qed`.
- `proof_auto.v` (safety_wit_1/2/3/4/6) is QCP-generated output and left untouched.

## Verification results

- symexec: success (re-run preserves an existing `proof_manual.v`: "manual proof file not updated
  ... already exists").
- Clean full-chain coqc (deps → goal → proof_auto → proof_manual → goal_check): all exit 0.
- Forbidden-lemma scan on `proof_manual.v`: no matches.
- `Print Assumptions`: entail_wit_1 / entail_wit_2 / return_wit_1 = "Closed under the global
  context"; safety_wit_5 depends only on the standard QCP framework axioms
  (`functional_extensionality_dep`, `CNotation.eval_addr_expr`) introduced by `entailer!` and the
  C memory model. No `admit`/`Admitted` in the manual proofs.

## Reference examples read

- `QCP_examples/Applications_human/LiteOS/GetSortLinkNextExpireTime.c` (+ its `_goal.v`) — Zpow→`^`.
- `SeparationLogic/examples/QCP_demos_LLM/two_d_int_array_proof_manual.v` — split_goal Abort idiom.
- `SeparationLogic/IntLib.v` — `%` = `Z.rem`, INT_MIN/INT_MAX notations.
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — pre_process/entailer!.
