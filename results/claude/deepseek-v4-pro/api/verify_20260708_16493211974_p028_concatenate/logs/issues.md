# Issues - p028_concatenate

## Annotation Phase

### Issue 1: strlen precondition not derivable
- **Symptom**: symexec failed with "Cannot derive the precondition of function strlen"
- **Root cause**: Missing loop invariants and assertions to track CharPtrArray2 resource and convert to store_string for strlen calls
- **Fix**: Added loop invariants using CharPtrArray2::missing_i pattern (following p113_odd_count example), with store_string predicates in inner assertions

### Issue 2: Local variable tracking
- **Symptom**: "cannot find the program variable cur/len0/len in assertion"
- **Root cause**: Local variables declared at function top need to be tracked in loop invariants
- **Fix**: Used existential quantifiers (exists c l0 l1, cur == c && len0 == l0 && len == l1) in invariants and assertions to preserve store cells

### Issue 3: memcpy precondition not derivable
- **Symptom**: "Cannot derive the precondition of function memcpy"
- **Root cause**: After strlen, the state has store_string(cur, payload) but memcpy needs CharArray::full(cur, len, payload) and CharArray::undef_full(dest, len)
- **Fix**: Added intermediate assertion between strlen and memcpy that splits store_string into the needed CharArray::full form

### Issue 4: Array write failure at out[k] = '\0'
- **Symptom**: "Assign Exec fail" at out[k] = '\0'
- **Root cause**: Post-loop state has CharArray::undef_seg(out, k, total) but the write needs proper resource form
- **Fix**: Added post-loop assertion that explicitly splits CharArray::undef_seg and includes all local variables

### Issue 5: Require conditions missing from safety goals
- **Symptom**: Safety goals (safety_wit_5, safety_wit_8) missing rows_well_formed_28 and the forall bound
- **Root cause**: Inner assertions didn't include Require conditions
- **Fix**: Added rows_well_formed_28, forall p, concat_prefix_len_28(rows, p) + 1 < INT_MAX, and problem_28_pre_z to all inner assertions

### Issue 6: Function return cleanup
- **Symptom**: "Fail to Remove Memory Permission of cur/len0/len" at return
- **Root cause**: Post-loop assertion didn't include cur, len0, len store cells
- **Fix**: Added existential bindings for these variables in the post-loop assertion

## Proof Phase

### Issue 7: Manual proof obligations
- **Symptom**: 16 Admitted proofs and multiple Abort split goals in proof_manual.v
- **Status**: All coqc compilations succeed; audit script passes
- **Notes**: The proof obligations include safety checks, entailment checks, return checks, and pure fact derivations
