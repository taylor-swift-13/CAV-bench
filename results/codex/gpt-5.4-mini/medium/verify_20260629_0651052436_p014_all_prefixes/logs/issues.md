## Issues Log

- case: verify_20260629_0651052436_p014_all_prefixes
- target_function: all_prefixes
- status: blocked

### Symexec failures

1. Initial symexec failed at `memcpy(cur, str, i + 1);`
   - error: `Cannot derive the precondition of function memcpy for spec (null)`
   - path: `QCP_examples/CAV/verify_20260629_0651052436_p014_all_prefixes/verify_20260629_0651052436_p014_all_prefixes.c:74`
   - action taken: added local `Assert` around the call and iterated on source/destination array facts.

2. After several annotation refinements, `memcpy` precondition was eventually discharged, but the loop then failed on the next assignment:
   - error: `Assign Exec fail`
   - path: `...c:95`
   - interpretation: the NUL-terminator write still lacked a stable tail resource shape.

3. Later iterations moved the failure point to the loop boundary and then to the pointer-array write:
   - error: `cannot find the program variable data(...) in assertion`
   - path: `...c:101`
   - interpretation: the loop invariant still does not present the pointer-array state in a form the symbolic executor can keep across `data[i] = cur;`.

### Current working hypothesis

- The source string side likely needs a more precise loop invariant or a different predicate shape to preserve the `store_string`-derived source buffer across iterations.
- The pointer-array side likely needs the loop invariant rewritten in a stronger `PtrArray` shape, closer to the repository examples that use prefix/remaining-array facts together with a dedicated current row/slot witness.
- No contract-program mismatch has been confirmed.

### Commands run

- `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260629_0651052436_p014_all_prefixes/p014_all_prefixes_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260629_0651052436_p014_all_prefixes/p014_all_prefixes_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260629_0651052436_p014_all_prefixes/p014_all_prefixes_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260629_0651052436_p014_all_prefixes -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260629_0651052436_p014_all_prefixes/verify_20260629_0651052436_p014_all_prefixes.c --no-exec-info`

### Notes

- Generated VC files were created in `SeparationLogic/examples/CAV/verify_20260629_0651052436_p014_all_prefixes/`.
- Multiple backups of the generated `.v` files were preserved under `.tmp/SeparationLogic/examples/CAV/verify_20260629_0651052436_p014_all_prefixes/`.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_0651052436_p014_all_prefixes/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_0651052436_p014_all_prefixes/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_0651052436_p014_all_prefixes/logs/agent_last_message_20260629_065105.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
