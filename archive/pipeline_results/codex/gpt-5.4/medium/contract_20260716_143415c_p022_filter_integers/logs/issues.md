RTE/UB audit:
- Strengthened the precondition to `values_size <= INT_MAX / 4` so `2 * values_size`, `2 * i + 1`, loop bounds, and `malloc((size_t)values_size * sizeof(int))` stay within a conservative signed-int bound in this normalized model.
- The verify-friendly interface writes the result length through `return_size`; on allocation failure it returns `0` and leaves `*return_size == 0`.

Semantic normalization:
- The raw reference uses `PyValue` records with tags `PY_INT`, `PY_DOUBLE`, and `PY_STRING`. The verify-friendly C entry point keeps only the information the function observes: a flat `int` array of `(type_tag, int_payload)` pairs. This preserves the mathematical behavior of filtering integer payloads, but discards unused double/string payload representation details.
- Retry fix 1: the previous attempt wrote `flat[2 * k]` and `flat[2 * k + 1]` directly inside the C contract. QCP wellformed parsing rejected that annotation form before symbolic execution started. The revised contract moves pair-structure and valid-tag constraints into definition-only Coq predicates `EncodedPyValues` and `FilterIntegersFlat`.
- Retry fix 2: the previous attempt still mentioned `__return.data` and `__return.size` for a struct-valued return. QCP wellformed parsing still rejected that shape with `Cannot take the address of an rvalue`. The current contract normalizes the API to the standard QCP pattern `int* result + int* return_size`, which avoids struct-return field access in annotations while preserving the observable function result.

Doc-path discrepancy:
- The requested files under `.agents/skills/annotation-filling/docs/` named `annotation-rules.md`, `predicate-first-annotation.md`, `array-predicate-selection.md`, `reference-cases.md`, `common-annotation-errors.md`, and `builtin-array-string-support.md` are not present in this checkout. I used the closest available QCP docs in the same allowed directory: `annotation-guide.md`, `pure-proposition-predicates.md`, `array-string-guide.md`, `qcp-reference-guide.md`, and `branch-control-annotation.md`.

Gate notes:
- `coqc ../mid/humaneval/p022_filter_integers.v` passed.
- `check_spec_wellformed` could not be run directly because the `check_spec_wellformed` executable is not installed in the current environment.
- The companion `.v` passed a definition-only sanity check: no `Axiom`, `Hypothesis`, `Parameter`, `Conjecture`, `Variable`, `Admitted`, `admit`, or `Abort` tokens were found.

Retry status:
- Attempt 1 failed the wellformed gate with `Cannot take the address of an rvalue`.
- Attempt 2 rewrote the contract to remove direct list-index expressions from annotation syntax, but still kept a struct-valued return contract.
- Attempt 3 normalizes the contract to an output-parameter style return and retains the definition-only companion predicates.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p022_filter_integers.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mCannot take the address of an rvalue in /tmp/wf_wn6ys2ij/p022_filter_integers.c:24:0 Start to symbolic execution on program : /tmp/wf_wn6ys2ij/p022_filter_integers.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.
