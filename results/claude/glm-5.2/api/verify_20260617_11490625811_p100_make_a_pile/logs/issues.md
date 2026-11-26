# Issues

## Summary
- Final result: success.
- Required audit script returned 0.

## Issues encountered and fixes
1. **Missing loop invariant for array-fill loop**
   - Symptom: `symexec` failed with `Lack of assertions in some paths for the loop` at the `for (i = 0; i < n; i++)` loop.
   - Location: `QCP_examples/CAV/verify_20260617_11490625811_p100_make_a_pile/verify_20260617_11490625811_p100_make_a_pile.c`.
   - Fix: added a predicate-first loop invariant describing the filled prefix as `sublist(0, i, make_pile(n0))` and the uninitialized suffix as `IntArray::undef_seg(data, i, n0)`, preserving struct fields and range/spec facts.

2. **Invalid `@pre` references in loop assertion**
   - Symptom: `symexec` reported `cannot find the program variable data/out in assertion, please check the @pre`.
   - Fix: removed inappropriate `data == data@pre` and `out == out@pre` references where QCP could not bind the program variable in that assertion context.

3. **Manual VC obligations for list/array facts**
   - Symptom: generated manual proof obligations included arithmetic range VCs, segment-to-full entailments, and the final return spec.
   - Location: `SeparationLogic/examples/CAV/verify_20260617_11490625811_p100_make_a_pile/p100_make_a_pile_proof_manual.v`.
   - Fix: proved required manual witnesses using `pile_int_range`, `IntArray` segment lemmas, and small mathematical lemmas for `make_pile` length and element lookup.

## References consulted
- QCP official skill docs requested by prompt.
- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_human/sum.c`
- `QCP_examples/QCP_demos_LLM/int_array.strategies`
- `SeparationLogic/examples/QCP_demos_LLM/int_array_strategy_proof.v`
- `SeparationLogic/examples/QCP_demos_LLM/undef_uint_array_strategy_proof.v`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`

## Final audit
- Command: `bash SeparationLogic/examples/CAV/verify_20260617_11490625811_p100_make_a_pile/run_audit.sh`
- Result: success (`[audit] SUCCESS`).
