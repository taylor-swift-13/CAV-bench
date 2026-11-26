RTE/UB audit:
- Restricted inputs to finite `float` values whose squared terms, pairwise sums of squares, and pairwise Pythagorean differences remain finite. This avoids NaN/Inf behavior and keeps every `fp32_*` expression in the contract within the finite model.

Implementation repair:
- The raw sketch used `abs(...)` on float expressions. In C, `abs` is an integer function, so the raw sketch is not type-correct for the intended floating-point behavior. The generated `mid` implementation preserves the intended epsilon-window test with direct comparisons against `1e-4f`.
- The function keeps an `int` return with explicit `1` / `0` results. This matches the body behavior and avoids the `_Bool` parser issue seen in retry attempt 1.
- Attempt 7 replaced the fragile nested disjunction postcondition with the simpler QCP implication pattern used by official examples:
  `(__return == 1 => P) && (__return == 0 => !P1 && !P2 && !P3)`
  plus `0 <= __return && __return <= 1` and trailing `emp`.

Gate status:
- `type check_spec_wellformed` still reports `not found` in this shell, so I could not run the official wellformed gate locally.
- `cc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p157_right_angle_triangle.c` passed after the attempt 7 edit.
- No companion `.v` file was needed because the contract states the functional effect directly and introduces no external Rocq predicate.

Documentation note:
- The exact paths named in the task under `.agents/skills/annotation-filling/docs/` do not exist in this checkout.
- The closest available in-repo QCP docs read before editing were:
  - `.agents/skills/annotation-filling/docs/annotation-guide.md`
  - `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  - `.agents/skills/annotation-filling/docs/array-string-guide.md`
  - `.agents/skills/annotation-filling/docs/qcp-reference-guide.md`
  - `.agents/skills/annotation-filling/docs/branch-control-annotation.md`

Prior gate failures retained for traceability:
- Attempt 1: `unexpected PT_IDENT, expecting PT_SEMI`
- Attempts 2-6: `unexpected PT_STARSLASH, expecting PT_RPAREN or PT_COLON`

Current status:
- The malformed postcondition from attempts 2-6 has been removed from `../mid/humaneval/p157_right_angle_triangle.c`.
- Official QCP wellformed success is still unconfirmed until the real runner is available in this environment.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p157_right_angle_triangle.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mbison: syntax error, unexpected PT_STARSLASH, expecting PT_RPAREN or PT_COLON in /tmp/wf_12ttwqn8/p157_right_angle_triangle.c:37:2 Start to symbolic execution on program : /tmp/wf_12ttwqn8/p157_right_angle_triangle.c Start to parse strategies file int_array File Path: /home/y`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260717_102611c_p157_right_angle_triangle/logs/agent_stderr_20260717_105433.log`
- Detail: `external agent run exceeded remaining timeout budget of 97 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260717_102611c_p157_right_angle_triangle/logs/agent_stderr_20260717_105433.log`
- Detail: `external agent run exceeded remaining timeout budget of 97 seconds`
