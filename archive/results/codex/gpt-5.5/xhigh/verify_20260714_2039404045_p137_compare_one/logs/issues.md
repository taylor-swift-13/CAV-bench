# Issues

## contract_program_mismatch_blocker

- Case: `p137_compare_one`
- Active C: `QCP_examples/CAV/verify_20260714_2039404045_p137_compare_one/verify_20260714_2039404045_p137_compare_one.c`
- Bare spec: `SeparationLogic/examples/CAV/verify_20260714_2039404045_p137_compare_one/deps/p137_compare_one.v`
- Gate: canonical symbolic execution, restored staged contract.
- Command evidence: `linux-binary/symexec ... -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260714_2039404045_p137_compare_one/verify_20260714_2039404045_p137_compare_one.c --no-exec-info`
- Exit: 1.
- Key diagnostic: `Cannot unify types fp64 and Z ... verify_20260714_2039404045_p137_compare_one.c:51:0`.

The read-only bare spec compiles, but it specifies string inputs by exact real-number parsing:
`value_of_impl (VStr s) = string_to_R s`, and `compare_one_impl` compares those exact `R` values.

The C program does not compare exact parsed reals for strings. In `any_to_double`, string inputs are copied into a local buffer and passed to `atof`; `compare_one` then compares the resulting C `double` values with `==` and `<`. This rounds decimal strings to binary64 before comparison.

Concrete counterexample under the current binary64 semantics:

- `atype = ANY_STRING`, `as = "9007199254740992"`
- `btype = ANY_STRING`, `bs = "9007199254740993"`
- Both strings satisfy the length and valid-string side conditions.
- The spec parses them as distinct exact real values, so `problem_137_spec` selects the second value.
- Binary64 conversion rounds both strings to `9007199254740992`, so the executable comparison takes the equality branch and returns `"None"`.

This is not an annotation-strength issue: adding invariants or proof helpers cannot make a rounded `double` comparison implement the exact-`R` string comparison required by `p137_compare_one.v`. The case must return to Contract/user decision: either the spec must model binary64/`atof` rounding, or the program must compare exact decimal strings instead of rounded doubles.

Relevant allowed references read: `QCP_examples/stdlib/string.h`, `SeparationLogic/stdlib/string_lib.v`, `QCP_examples/QCP_demos_LLM/sll_insert_sort.c`, and QCP official skill/docs listed in the prompt.

Final Result: Fail
