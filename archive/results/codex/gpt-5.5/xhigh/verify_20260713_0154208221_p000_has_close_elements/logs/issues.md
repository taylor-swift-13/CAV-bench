# Issues

## toolchain_parse_blocker

- Case: `p000_has_close_elements`
- Active C: `QCP_examples/CAV/verify_20260713_0154208221_p000_has_close_elements/verify_20260713_0154208221_p000_has_close_elements.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260713_0154208221_p000_has_close_elements`

The canonical symbolic execution command could not parse the preserved original C source. After making the supplied `linux-binary/symexec` path executable so the exact command could run, symexec failed at the first line:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0154208221_p000_has_close_elements/verify_20260713_0154208221_p000_has_close_elements.c:1:9
```

The failing source line is the original system include:

```c
#include <stdbool.h>
```

The active runner audit preserves this token stream as part of the original executable source, so changing the angle-bracket includes to quoted QCP includes would violate the source-preservation boundary. This failure occurs before annotation, VC generation, or proof work can begin. A bounded search of the allowed QCP example/proof trees found no `float` usage, which is consistent with the active source being outside the supported QCP C subset as staged.

## Generated-file state

The failed symexec attempt created empty target files:

- `p000_has_close_elements_goal.v`
- `p000_has_close_elements_proof_auto.v`
- `p000_has_close_elements_proof_manual.v`
- `p000_has_close_elements_goal_check.v`

These files are not acceptance evidence because symbolic execution returned nonzero before reaching a valid generated VC set.

## Missing requested docs

The prompt requested these QCP docs, but they are absent in this checkout:

- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/vc-proving/docs/`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`

Available replacement guidance was read from `annotation-guide.md`, `pure-proposition-predicates.md`, `qcp-reference-guide.md`, `vc-checking` docs, `group-worker-proving` proof docs, and `final-check` docs.

## Resolution

No annotation or proof edit can make the supplied canonical symexec command parse this source while also preserving the original source token stream required by the runner audit. This is not a confirmed `contract_program_mismatch_blocker`; it is a QCP toolchain/source-subset blocker.
