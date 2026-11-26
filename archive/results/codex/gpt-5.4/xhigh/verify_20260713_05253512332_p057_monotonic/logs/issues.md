# Issues

## 1. QCP parser rejected system headers before any annotation work

- Symptom:
  `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`
- Command:
  the runner-provided `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260713_05253512332_p057_monotonic/verify_20260713_05253512332_p057_monotonic.c --no-exec-info`
- Location:
  [verify_20260713_05253512332_p057_monotonic.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260713_05253512332_p057_monotonic/verify_20260713_05253512332_p057_monotonic.c:1)
- Resolution:
  removed `<stdbool.h>`, `<stddef.h>`, `<stdlib.h>`, `<math.h>`, `<string.h>`, `<stdio.h>` and replaced them with a local `bool/true/false` definition so the QCP parser could continue.

## 2. Baseline post-parse symexec crashed before producing usable VC

- Symptom:
  `symexec` exited with code `139` after parser cleanup, leaving zero-byte target `.v` files.
- Location:
  active Coq dir `SeparationLogic/examples/CAV/verify_20260713_05253512332_p057_monotonic/`
- Follow-up:
  this led to the current shape-only float-array experiment so the memory-read precondition could be investigated explicitly.

## 3. Current blocker: float-array memory reads are not derivable in the current QCP mirror

- Current symptom:
  `fatal error: Cannot derive the precondition of Memory Read.`
- Repro command:
  the runner-provided `linux-binary/symexec ... --no-exec-info`
- Repro location:
  [verify_20260713_05253512332_p057_monotonic.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260713_05253512332_p057_monotonic/verify_20260713_05253512332_p057_monotonic.c:27)
- Current experimental support files:
  [float_array_def.h](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260713_05253512332_p057_monotonic/float_array_def.h:1)
  [float_array.strategies](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260713_05253512332_p057_monotonic/float_array.strategies:1)
- What was tried:
  strategy cell tokens `FLOAT`, `float`, and `F32` were all rejected by the strategy parser as `unexpected IDENT`
  generalized `store(..., ?ty, ...)` and `data_at(..., ?ty, ...)` rules parse, but they still do not match the precondition generated for `l[i]`
  explicit pure assertions before `l[i]` and `l[i-1]` do not change the failure, so this is not just a missing index-bound fact
- Evidence:
  with the current parsable `float_array.strategies`, symexec gets past strategy parsing and stops exactly at the first float array read
- Assessment:
  in this QCP mirror, float array reads do not appear to expose a usable strategy-level memory cell form analogous to the official `IntArray` / `UIntArray` / `CharArray` workflows. I could not reach generated VC, so proof and final-check could not start.

## Official references read before editing

- [../skills/verify/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/skills/verify/SKILL.md:1)
- [.agents/skills/verification-orchestrator/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/verification-orchestrator/SKILL.md:1)
- [.agents/skills/annotation-filling/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-filling/SKILL.md:1)
- [.agents/skills/annotation-checking/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-checking/SKILL.md:1)
- [.agents/skills/vc-checking/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/vc-checking/SKILL.md:1)
- [.agents/skills/group-worker-proving/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/group-worker-proving/SKILL.md:1)
- [.agents/skills/final-check/SKILL.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/final-check/SKILL.md:1)
- [.agents/skills/annotation-checking/docs/spec-quality-checklist.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-checking/docs/spec-quality-checklist.md:1)
- [.agents/skills/annotation-filling/docs/annotation-guide.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-filling/docs/annotation-guide.md:1)
- [.agents/skills/annotation-filling/docs/pure-proposition-predicates.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-filling/docs/pure-proposition-predicates.md:1)
- [.agents/skills/annotation-filling/docs/array-string-guide.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/annotation-filling/docs/array-string-guide.md:1)
- [.agents/skills/vc-checking/docs/vc-checking-guide.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/vc-checking/docs/vc-checking-guide.md:1)
- [.agents/skills/group-worker-proving/docs/coq-tooling-policy.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/group-worker-proving/docs/coq-tooling-policy.md:1)
- [.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md:1)
- [.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md:1)
- [.agents/skills/group-worker-proving/docs/reference-cases.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/group-worker-proving/docs/reference-cases.md:1)
- [.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md:1)
- [.agents/skills/final-check/docs/final-check-guide.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md:1)

## Official example/tutorial files read for this case

- [QCP_examples/QCP_demos_LLM/array_auto.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/array_auto.c:118)
- [QCP_examples/QCP_demos_LLM/bubble_sort.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/bubble_sort.c:1)
- [QCP_examples/QCP_demos_LLM/sortArray.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/sortArray.c:1)
- [QCP_examples/Applications_human/convex_hull/convex_hull_def.h](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/Applications_human/convex_hull/convex_hull_def.h:1)
- [QCP_examples/Applications_human/convex_hull/point_array.strategies](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/Applications_human/convex_hull/point_array.strategies:1)
- [SeparationLogic/stdlib/string_lib.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/stdlib/string_lib.v:37)
- [SeparationLogic/examples/QCP_demos_LLM/array_shape_strategy_proof.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM/array_shape_strategy_proof.v:1)

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05253512332_p057_monotonic/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05253512332_p057_monotonic/logs/verify_audit.json:categories=contract_weakening,executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05253512332_p057_monotonic/logs/agent_last_message_20260713_052535.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
