# Issues

- Initial symexec failed on standard angle-bracket includes (`#include <...>`). Resolved by keeping only QCP-readable quoted verification headers in the active annotated C mirror.
- Symexec then failed on QCP-unfriendly standard-library casts around `malloc`/`qsort` and missing standard identifiers (`malloc`, `free`, `qsort`, `NULL`). Resolved in the active QCP mirror by using QCP-style declarations and `0` for null.
- No manual VC obligations were generated. `p037_sort_even_proof_manual.v` is empty and contains no `Admitted.`, `Axiom`, or `Abort.`.

References read:
- `../skills/verify/SKILL.md`
- `.agents/skills/{verification-orchestrator,annotation-filling,annotation-checking,vc-checking,group-worker-proving,final-check}/SKILL.md`
- Requested QCP annotation/proof/final-check docs under `.agents/skills/`
- Related allowed examples: `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `QCP_examples/Applications_human/cnf_trans/cnf_trans.c`, `QCP_examples/Applications_human/alpha_equiv/ast.h`
