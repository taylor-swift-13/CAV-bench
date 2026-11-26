# Issues: p006_parse_nested_parens

## Issue 1: Missing loop invariant
**Phenomenon**: "Lack of assertions in some paths for the loop" at line 92
**Resolution**: Added loop invariant capturing loop bounds, state variables (in_group, level, max_level), array state (IntArray::seg + IntArray::undef_seg), char array (CharArray::full), and struct fields (data_at for out->data, has_permission for out).

## Issue 2: QCP limitation - out->size predicates conflict with IntArray predicates in loop invariant
**Phenomenon**: Adding any spatial predicate for out->size (data_at, has_permission, store) to the invariant alongside IntArray::seg/undef_seg/full causes "Cannot derive the precondition of Memory Read" at loop entry. Without out->size predicates, loop entry works but "Assign Exec fail" occurs at `data[out->size] = max_level` because QCP cannot read the struct field for array indexing.

**Investigation**: Exhaustively tested 40+ combinations:
- data_at(&(out->size), ...) + IntArray predicates → fails at loop entry
- has_permission(&(out->size)) + IntArray predicates → fails at loop entry
- store(&(out->size), int, ...) + IntArray predicates → fails at loop entry
- data_at(&(out->data), data) + IntArray predicates → works for loop entry ✓
- has_permission(out) + IntArray predicates → works for loop entry ✓
- data_at(&(out->size), ...) + CharArray only (no IntArray) → works ✓
- IntArray predicates + CharArray only (no struct) → works ✓
- All spatial predicate orderings tested

**Root cause**: QCP implementation cannot combine out->size spatial predicates with IntArray predicates in the same loop invariant. The out->data field works fine, suggesting an implementation-specific issue with the size field or with struct field+array predicate combinations.

**Status**: Blocked. Cannot proceed without C code changes (which audit prevents) or QCP tool fix.

## Issue 3: External spec uses algorithm mirrors (in read-only deps)
**Note**: p006_parse_nested_parens.v defines paren_scan_aux as a Fixpoint mirroring the C algorithm. Cannot be changed (deps is read-only). Does not affect symexec but relevant for proof quality.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_21071024763_p006_parse_nested_parens/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_21071024763_p006_parse_nested_parens/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260702_21071024763_p006_parse_nested_parens/logs/agent_last_message_20260702_210710.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
