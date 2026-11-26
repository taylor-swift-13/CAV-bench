Issue 1: Undefined external semantic predicate in contract

- Location: `../mid/humaneval/p003_below_zero.c`
- Contract fragment: `/*@ Extern Coq (sum : list Z -> Z) */` and every `sum(sublist(...))` occurrence in `Require` / `Ensure`
- Reason: Under `.agents/skills/annotation-checking/docs/spec-quality-checklist.md` and `../skills/eval/SKILL.md`, an external Rocq predicate/function that carries the problem semantics must have a visible definition-only spec source. The eval artifacts contain no companion `../output/eval_20260718_114337e_p003_below_zero/original/p003_below_zero.v`, so the mathematical meaning of `sum` is not provided in the judged artifact set. Because the postcondition’s behavioral claim is expressed through that undefined external symbol, the contract cannot be accepted as a complete semantic characterization.

Issue 2: Required QCP guidance document path is missing

- Location requested by task: `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- Reason: The file does not exist at the specified path in this workspace, so that required repo guidance could not be read exactly as instructed. The verdict below therefore relies on the repo eval skill and the available spec-quality checklist, plus direct inspection of the target contract.
