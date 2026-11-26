# Issues — p049_modp (verify_20260721_06371123312_p049_modp)

## Case summary
- Target function: `p049_modp` (compute `2^n mod p` via a `for` loop `out=(out*2)%p`).
- Contract (`Require`/`Ensure`) kept unchanged; only verification annotations (loop invariant) and `proof_manual.v` were edited.
- Spec deps `deps/p049_modp.v` (read-only) defines:
  - `problem_49_pre n p := n >= 0 /\ p > 0`
  - `problem_49_spec n p output := (n >= 0 /\ p > 0) -> output = (2^n) mod p`

## Issue 1 — broken include path in staged C
- Symptom: staged C used `#include "../../verification_stdlib.h"`, which resolves to `QCP_examples/verification_stdlib.h` (absent). The symexec command only passes `-IQCP_examples/stdlib/ -IQCP_examples/QCP_demos_LLM/`.
- Fix: changed to bare `#include "verification_stdlib.h"`, resolving via `-IQCP_examples/QCP_demos_LLM/` (AGENTS.md bare-include rule).

## Issue 2 — `mod` not a valid infix operator in QCP annotation
- Symptom: `bison: syntax error, unexpected PT_IDENT ... expecting PT_STARSLASH` at `out == Zpow(2, i) mod p`. The QCP annotation parser tokenizes `mod` as a plain identifier.
- Analysis: confirmed the C `%` operator is modeled as `Z.rem` via `Notation "x % y" := (Z.rem x y)` in `SeparationLogic/SeparationLogic/IntLib.v`; the spec uses Coq `Z.modulo` (`2^n mod p`). `Zpow(2, i)` itself renders fine as Coq `2^i` (= `Z.pow 2 i`), matching the spec.
- Fix: expressed the loop invariant without any modulo operator, using the Euclidean-division identity as a predicate-first invariant:
  ```
  exists k, 0 <= out && out < p && Zpow(2, i) == out + k * p
  ```
  This states `out = 2^i mod p` (for `p > 0`) without an algorithm mirror and without the unsupported `mod` infix. Symexec then generated clean VCs.

## Issue 3 — stale empty proof_manual.v blocked symexec
- Symptom: `Warning: manual proof file not updated. file open failed or file already exists.` An empty `proof_manual.v` left from a prior run prevented symexec from emitting the manual obligation template.
- Fix: deleted the empty file and re-ran symexec, which produced the 4 manual obligations.

## Issue 4 — `%` parsed as Coq scope delimiter inside proof types
- Symptom: `Unknown scope delimiting key p_pre` on `assert (Hr : 0 <= (out * 2) % p_pre < p_pre)`. Inside a Coq type annotation, `e % scope` is interpreted as a scope delimiter, so the IntLib `Z.rem` notation `%` was shadowed.
- Fix: wrote `Z.rem (out * 2) p_pre` explicitly in all proof assertions/hypotheses. The generated goal's `(out * 2) % p_pre` is the same term (notation), so `lia`/`nia` still match them.

## Issue 5 — `Zrem_lt_pos_pos` not available in Coq 8.20
- Symptom: `The variable Zrem_lt_pos_pos was not found`. The `Zrem_*` aliases from `Zquot.v` are not exported by `ZArith` in this build.
- Fix: derived the `Z.rem` range bound from available lemmas:
  - lower bound `0 <= Z.rem a b` via `Z.rem_nonneg` (needs `b <> 0`, `0 <= a`),
  - upper bound via `Z.rem_bound_abs` (`Z.abs (Z.rem a b) < Z.abs b`) plus `Z.abs_eq` to turn `Z.abs` into identity under `0 <= ...` and `0 < p_pre`.

## Issue 6 — wrong rewrite direction in return VC
- Symptom: `Found no subterm matching "n_pre" in PreH8` for `rewrite <- Hi in PreH8` with `Hi : i = n_pre`.
- Fix: `PreH8 : 2^i = out + k * p_pre` contains `i`, so use `rewrite Hi in PreH8` (replace `i` by `n_pre`) to obtain `2^n_pre = out + k * p_pre`.

## Issue 7 — connecting C `%` (`Z.rem`) to spec `mod` (`Z.modulo`)
- Step VC (entail_wit_2): the loop body yields `out' = (out*2) % p_pre = Z.rem (out*2) p_pre`. Witness for the existential `k'` is `Z.quot (out*2) p_pre + 2 * k_2`, justified by `Z.quot_rem' : a = b*(a÷b) + Z.rem a b` plus `2^(i+1) = 2*2^i = 2*(out + k_2*p)` (via `Z.pow_add_r`, `Z.pow_1_r`); the residual equality is closed by `nia`.
- Return VC (return_wit_1 / split_goal_1): from `i = n_pre` (PreH1 ∧ PreH3) and `2^i = out + k*p_pre` with `0 <= out < p_pre`, `Zmod_unique` gives `out = (2^n_pre) mod p_pre`, discharging `problem_49_spec n_pre p_pre out`.

## Manual obligations discharged (4)
| Lemma | VC | Tactic core |
|-------|----|-------------|
| `proof_of_modp_entail_wit_1` | loop entry (i=0, out=1) | `Exists 0`; `Z.pow_0_r`; `lia` |
| `proof_of_modp_entail_wit_2` | loop step | `Exists (Z.quot (out*2) p_pre + 2*k_2)`; `Z.rem_nonneg`/`Z.rem_bound_abs`/`Z.abs_eq`; `Z.pow_add_r`/`Z.pow_1_r`/`Z.quot_rem'`; `nia` |
| `proof_of_modp_return_wit_1_split_goal_1` | return (pure) | `Zmod_unique`; `lia` |
| `proof_of_modp_return_wit_1` | return (disjunction) | `Zmod_unique`; `lia` |

## Final-check
- No `Admitted`/extra `Axiom`/`Abort` in `proof_manual.v` (only the `Axioms` module name in a `Require Import`).
- No forbidden lemma (logic_equiv_*/derivable1_*/sepcon_emp_*/... ) used.
- `proof_manual.v` contains only the 4 witness lemmas; no top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`/`Parameter`/`Axiom`.
- No `common_case_formal_lib` for this case (spec lives in read-only `deps/p049_modp.v`); no helper migration needed.
- Dependency-ordered coqc (deps → goal → proof_auto → proof_manual → goal_check) all exit 0.
