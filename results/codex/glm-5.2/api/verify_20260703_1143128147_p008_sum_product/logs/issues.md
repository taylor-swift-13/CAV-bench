# Issues Log — p008_sum_product

## Case
- C file: `QCP_examples/CAV/verify_20260703_1143128147_p008_sum_product/verify_20260703_1143128147_p008_sum_product.c`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260703_1143128147_p008_sum_product`
- Target function: `p008_sum_product`
- Verification mode: direct proof

## Annotation
- Added a single `Inv Assert` inside the `for` loop tracking:
  - `sum == prefix_sum(lv, i)`
  - `product == prefix_product(lv, i)`
  - plus frame facts (`numbers`, `out` cells, bounds, `problem_8_pre`, `list_int_range`, `prefix_sum_product_int_range`).
- Function-level `Require` / `Ensure` contract preserved unchanged (only verification annotation added).
- Spec definitions in `deps/p008_sum_product.v` are mathematical predicates (`problem_8_spec`, `prefix_sum`, `prefix_product`, `list_int_range`, `prefix_sum_product_int_range`), not algorithm mirrors.

## Manual witnesses (5)
| Witness | Type | Discharge |
|---|---|---|
| `safety_wit_5` | sum overflow guard | `prefix_sum` step lemma + `prefix_sum_product_int_range` |
| `safety_wit_6` | product overflow guard | `prefix_product` step lemma + `prefix_sum_product_int_range` |
| `entail_wit_1` | loop-entry entailment | `prefix_sum/prefix_product` base case (`sublist 0 0 = nil`) |
| `entail_wit_2` | loop-step entailment | `prefix_sum/prefix_product` step lemma |
| `return_wit_1` | return entailment | `prefix_sum/prefix_product` full-range → `fold_left`, cell-to-seg conversion |

Auto-proven by symexec: `safety_wit_1..4,7..9`.

## Issues found and resolved

### 1. `H is already used` naming conflict in `return_wit_1`
- **Symptom**: `coqc` failed at `p008_sum_product_proof_manual.v:141` with `Error: H is already used.`
- **Cause**: After `pre_process` the proof context already contained a hypothesis named `H`; the `intros m H` in the spatial branch of `return_wit_1` collided with it.
- **Fix**: Renamed `intros m H` → `intros m Hsp` and updated the subsequent `destruct H as` → `destruct Hsp as`. No semantic change.
- **Result**: `proof_manual.v` compiles cleanly.

## Final-check audit
- symexec re-run confirmed generated `goal.v` / `proof_auto.v` byte-identical (md5 unchanged); `proof_manual.v` preserved.
- Full dependency-ordered coqc chain passes: deps → goal → proof_auto → proof_manual → goal_check.
- No `Admitted` / extra `Axiom` in `proof_manual.v` or `deps/p008_sum_product.v` (only standard `Axioms` module import).
- `proof_manual.v` contains only 5 witness `Lemma` proofs — no helper lemmas, no forbidden top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`.
- Frozen-prefix / formal-file boundary: `deps/` is read-only staged spec; `proof_manual.v` only has witness proofs.

Final Result: Success
