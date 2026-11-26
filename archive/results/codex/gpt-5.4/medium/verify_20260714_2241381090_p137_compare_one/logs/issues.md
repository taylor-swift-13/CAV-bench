# issues

## contract_program_mismatch_blocker

- Failure gate: contract/program semantic mismatch before proof work can soundly proceed.
- Target case:
  `QCP_examples/CAV/verify_20260714_2241381090_p137_compare_one/verify_20260714_2241381090_p137_compare_one.c`
  and
  `SeparationLogic/examples/CAV/verify_20260714_2241381090_p137_compare_one/deps/p137_compare_one.v`
- Relevant program lines:
  `verify_20260714_2241381090_p137_compare_one.c:34-46`
  and
  `verify_20260714_2241381090_p137_compare_one.c:72-83`
- Relevant contract/spec lines:
  `p137_compare_one.v:100-149`
  and
  `p137_compare_one.v:164-179`

### Key mismatch

The spec interprets string inputs by `string_to_R` as exact mathematical reals:

- `value_of_impl (VStr s) = string_to_R s` at `p137_compare_one.v:108-113`
- `compare_one_impl` compares those exact reals at `p137_compare_one.v:121-127`

The C program does not compare exact string reals. It:

1. rewrites `,` to `.` into `buf`,
2. calls `atof(buf)`,
3. compares the resulting `double` values.

That is visible at `verify_20260714_2241381090_p137_compare_one.c:37-45` and `:72-80`.

So the program compares binary64-rounded values, while the contract compares exact reals for strings and exact `fp64_to_R_total` for double inputs.

### Concrete counterexample

Use:

- `atype = ANY_STRING`
- `atext = "0.1"`
- `btype = ANY_DOUBLE`
- `bd = 0.1` as a C `double`

Why the precondition allows it:

- `string_to_R "0.1" = Some (1 / 10)` by the parser/spec shape at `p137_compare_one.v:100-106`
- `value_rep_c_137` accepts the string case and the finite double case at `p137_compare_one.v:144-149`

What the spec requires:

- the string side denotes exact real `1/10`
- the double side denotes `fp64_to_R_total bd`
- for binary64 `0.1`, `fp64_to_R_total bd` is the exact real of the stored binary64, not exact decimal `1/10`
- therefore the two semantic values are different, so `compare_one_impl` does **not** return `None`

What the C program does:

- `atof("0.1")` produces the same binary64 value as the C literal / argument `0.1`
- then `numa == numb` is true
- the program returns the `"None"` branch at `verify_20260714_2241381090_p137_compare_one.c:75-79`

Therefore the program returns `None` on an input where `problem_137_result_c` requires one side to be strictly larger. This is a genuine semantic conflict between the current contract and the original program, not a missing annotation/proof lemma.

### Symexec evidence collected before blocker conclusion

Command used:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260714_2241381090_p137_compare_one/p137_compare_one_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260714_2241381090_p137_compare_one/p137_compare_one_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260714_2241381090_p137_compare_one/p137_compare_one_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260714_2241381090_p137_compare_one -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260714_2241381090_p137_compare_one/verify_20260714_2241381090_p137_compare_one.c --no-exec-info
```

Observed parser/type failure while exploring annotation shapes:

`fatal error: Cannot unify types fp64 and Z in ...verify_20260714_2241381090_p137_compare_one.c:51:0`

After isolating the contract enough to let symexec continue, the next failure was:

`fatal error: Cannot find the function spec name anonymous for function any_to_double in ...verify_20260714_2241381090_p137_compare_one.c:65:4`

Those failures are downstream symptoms of the same root issue: any sound contract for `any_to_double` / `compare_one` must choose between exact-real string semantics and actual binary64-rounding semantics, and the current read-only contract chooses the former while the C code implements the latter.

### Why this cannot be repaired in Verify

- The deps spec file is read-only.
- The executable C program must be preserved.
- Fixing the mismatch requires a Contract/user decision:
  either change the spec to model binary64 rounding of parsed strings,
  or change the program to compare exact-decimal semantics instead of `atof`-produced doubles.

Final Result: Fail
