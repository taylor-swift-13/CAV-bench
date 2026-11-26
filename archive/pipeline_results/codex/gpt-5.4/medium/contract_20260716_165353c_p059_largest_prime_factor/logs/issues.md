Gate gap: `check_spec_wellformed` is not available on `PATH` in this environment (`/bin/bash: check_spec_wellformed: command not found`), so the C contract could not be runner-validated here.

Doc path mismatch: the requested `.agents/skills/annotation-filling/docs/{annotation-rules,predicate-first-annotation,array-predicate-selection,reference-cases,common-annotation-errors,builtin-array-string-support}.md` files do not exist in this checkout. Used the available files in the same directory as in-repo replacements:
- `.agents/skills/annotation-filling/docs/annotation-guide.md`
- `.agents/skills/annotation-filling/docs/array-string-guide.md`
- `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `.agents/skills/annotation-filling/docs/qcp-reference-guide.md`
- `.agents/skills/annotation-filling/docs/branch-control-annotation.md`

RTE/UB audit:
- Added `n <= 2147395599` to exclude signed-overflow UB in the loop guard `i * i <= n`. For `n >= 2147395600`, the iteration after `i = 46340` would evaluate `46341 * 46341`, which overflows 32-bit signed `int`.
- `n % i` and `n / i` are safe because the loop index starts at `2`, only increments positively, and division happens only under `n % i == 0`.
