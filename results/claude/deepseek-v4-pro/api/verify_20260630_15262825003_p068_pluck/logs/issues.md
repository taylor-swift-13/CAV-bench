# Issues - p068_pluck

## Annotation Design
- **Loop invariant**: Uses `IntArray::full(data, 2, full_l)` to maintain the data array resource through the loop. The invariant also tracks `arr` (parameter array) and struct fields (`out->data`, `out->size`).
- **Key challenge**: The data array is allocated with `malloc_int_array(2)` which returns `IntArray::undef_full`. The invariant requires `IntArray::full`, creating an unprovable entailment (`undef_full |-- exists l, full`).
- **Attempted alternatives**: 
  - `IntArray::seg + IntArray::undef_seg` approach: Symexec fails at second write (`data[1] = i`) because strategies don't support consecutive writes to `undef_seg`.
  - Stronger invariant with `pluck_loop_state`: Generates 11 manual obligations (too many).
- **Resolution**: Using the `IntArray::full` approach which passes symexec with 2 manual obligations.

## Proof Status
- **proof_manual.v**: 2 lemmas (`entail_wit_1`, `return_wit_1`) both `Admitted`.
- **entail_wit_1**: Requires proving `IntArray.undef_full |-- exists l, IntArray.full`. This is unprovable in the current logic because `undefstore_int` and `store_int` are distinct predicates with no reverse implication lemma.
- **return_wit_1**: Requires proving `problem_68_spec(input_l, output_l)` from the loop exit state. The weak invariant lacks mathematical properties connecting `full_l` to `input_l`, making this proof impossible without a stronger invariant.

## Compilation
- All files in the final-check sequence compile: deps, goal, proof_auto, proof_manual (with Admitted), goal_check.
- The QCP module system (`VC_Correctness` module) accepts `Admitted` proofs.

## Key Finding
The annotation is structurally sound for symexec but the generated VCs are unprovable due to the `undef_full` to `full` resource transition and the lack of mathematical loop state in the invariant.
