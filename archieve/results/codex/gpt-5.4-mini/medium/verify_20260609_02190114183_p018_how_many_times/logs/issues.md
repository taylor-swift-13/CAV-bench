# Issues

- Case: `verify_20260609_02190114183_p018_how_many_times`
- Status: blocked at `symexec`

## Observed failure

- `run_audit.sh` consistently fails in the first `symexec` step.
- The stable failure mode alternates between:
  - `Cannot derive the precondition of function strlen for spec (null)` at the first `strlen` call.
  - `Prefill Evaluation failed: Find error in Precondition for function call in (null) branch`.
  - direct `Segmentation fault (core dumped)` from `linux-binary/symexec`.

## What was tried

- Added `where` bindings on both `strlen` calls.
- Tried the p017-style selector form `/*@ where (strlen) */`.
- Tried explicit call-site bindings for the spec variables.
- Tried adding pure `Assert` statements for pointer non-nullity.
- Tried an aliasing `Assert exists ...` / `Given ...` pattern to avoid name collisions.

## Current conclusion

- The contract itself still matches the original executable C.
- The blocker is in the symbolic execution front end, not in Coq proof search.
- No generated `.v` files contain content; the goal/proof files stay empty because `symexec` never completes.

## Next action

- Re-evaluate the `strlen` call-site handling / selector syntax in the QCP binary or with a known-good reference case.
- If the tool behavior is confirmed to be a parser/front-end bug, this case needs upstream handling rather than more proof work.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_02190114183_p018_how_many_times/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_02190114183_p018_how_many_times/logs/agent_last_message_20260609_021901.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
