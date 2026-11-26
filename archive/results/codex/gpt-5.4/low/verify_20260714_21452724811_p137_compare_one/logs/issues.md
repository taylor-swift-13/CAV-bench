# Issues

## contract_program_mismatch_blocker

- Failure gate: contract/program semantic mismatch before a sound verification path exists.
- Relevant files:
  - `QCP_examples/CAV/verify_20260714_21452724811_p137_compare_one/verify_20260714_21452724811_p137_compare_one.c`
  - `SeparationLogic/examples/CAV/verify_20260714_21452724811_p137_compare_one/deps/p137_compare_one.v`
- Key symexec evidence:
  - Ran the required command from `QualifiedCProgramming/`.
  - With the original contract, symexec stops at the `compare_one` contract with `Cannot unify types fp64 and Z ...:51:0`.
  - After temporarily reducing the contract only for diagnosis, symexec proceeds into `compare_one` and exposes that `any_to_double` has no callable spec. This showed the contract parse issue was not the real end-state blocker.
- Contract/source semantic conflict:
  - In `deps/p137_compare_one.v`, `value_rep_c_137` maps tagged doubles to `VFloat (fp64_to_R_total d)` and tagged strings to `VStr (string_of_list_z_137 text)` together with `string_to_R ... = Some r`.
  - `problem_137_spec` then requires `res = compare_one_impl a b`, and `compare_one_impl` compares the exact reals returned by `value_of_impl`.
  - So the contract compares a decimal string by its exact decimal real value, while a tagged double is compared by the exact real denoted by its binary64 bit-pattern.
  - The C program does not do that. `any_to_double` converts strings with `atof` after replacing `,` by `.`, then `compare_one` compares the resulting binary64 values `numa` and `numb`.
- Concrete mismatch witness:
  - Take `a` as tagged double `0.1` and `b` as tagged string `"0.1"`.
  - Contract side:
    - double branch denotes `fp64_to_R_total(ad)`, the exact real of the binary64 value stored in `0.1`;
    - string branch denotes `string_to_R("0.1") = Some (1/10)`;
    - these are not equal, so `compare_one_impl` returns the larger tagged input, not `None`.
  - Program side:
    - `any_to_double(..., "0.1")` uses `atof("0.1")`, producing the same binary64 value as the `double` literal `0.1`;
    - therefore `numa == numb` holds and the program returns the `"None"` variant.
- Why annotation/proof cannot repair it:
  - The mismatch is in the executable semantics, not in missing invariants or helper lemmas.
  - Any proof of the current contract would require showing exact-decimal comparison agrees with binary64-rounded comparison for all allowed inputs, which is false.
  - Fixing this requires changing the contract semantics or changing the program to compare exact decimal values instead of `atof`-rounded doubles.

Final Result: Fail
