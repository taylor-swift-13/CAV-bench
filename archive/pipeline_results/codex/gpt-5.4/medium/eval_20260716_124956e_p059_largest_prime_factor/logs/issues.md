Issue 1: Over-strong precondition upper bound

- Location: `../mid/humaneval/p059_largest_prime_factor.c:8`
- Contract text: `n <= 2147302921`
- Reason: the loop guard uses `i * i <= n`. For 32-bit signed `int`, the precise safety-driven upper bound is `n <= 2147395600` because `46340 * 46340 = 2147395600` is still representable, while `46341 * 46341` overflows. The current contract excludes safe inputs in the interval `[2147302922, 2147395600]`, so it is stronger than required by memory/integer safety.

Issue 2: Requested QCP doc path missing

- Requested path: `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- Reason: the file does not exist in this workspace, so that requested source could not be read before judging. This did not block the semantic defect finding above, which follows directly from the visible C contract, companion `.v`, and the available spec-quality checklist.
