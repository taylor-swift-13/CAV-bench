# Issues

- The exact doc paths requested under `.agents/skills/annotation-filling/docs/`
  were not present in this checkout. I used the renamed files in the same allowed
  directory instead:
  `annotation-guide.md`, `array-string-guide.md`,
  `pure-proposition-predicates.md`, and `qcp-reference-guide.md`.
- RTE/UB audit for `../mid/humaneval/p071_triangle_area.c`:
  finite `float` inputs are required; the three pairwise sums must be finite;
  on the valid-triangle branch the semiperimeter, each Heron factor, and the
  radicand must all be finite, and the radicand must be nonnegative before the
  sqrt-style helper is called.
- Retry repair for attempt 5:
  removed all C-side `Import Coq` / `Extern Coq` dependencies from
  `../mid/humaneval/p071_triangle_area.c`;
  kept bare `#include "verification_stdlib.h"`;
  rewrote the helper stub contract to use only built-in float facts that already
  appear in `QCP_examples/QCP_demos_tutorial/float.c`;
  preserved `../mid/humaneval/p071_triangle_area.v` as a definition-only
  companion file with `he_pow_spec`, `valid_triangle_r`,
  `triangle_semiperimeter_r`, `triangle_area_radicand_r`, and `TriangleAreaSpec`.
- The generated mid C contains only function-level `Require` / `Ensure`
  annotations. It does not contain `Inv`, `Assert`, `which implies`, or
  verify-stage proof bridge annotations.
- Local gates run in this shell:
  `gcc -fsyntax-only -IQCP_examples/QCP_demos_LLM/ ../mid/humaneval/p071_triangle_area.c`
  passed, and `coqc ../mid/humaneval/p071_triangle_area.v` passed.
- The hidden `check_spec_wellformed` runner is not available in this shell, so
  the exact wellformed gate could not be rerun locally after the attempt-5
  repair.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p071_triangle_area.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mCannot unify types real and Z in /tmp/wf_4pbmb0d1/p071_triangle_area.c:14:0 Start to symbolic execution on program : /tmp/wf_4pbmb0d1/p071_triangle_area.c Start to parse function declaration of function he_external_pow`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260716_134656c_p071_triangle_area/logs/agent_stderr_20260716_141328.log`
- Detail: `external agent run exceeded remaining timeout budget of 208 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260716_134656c_p071_triangle_area/logs/agent_stderr_20260716_141328.log`
- Detail: `external agent run exceeded remaining timeout budget of 208 seconds`
