# Issues: p084_solve

## contract_program_mismatch_blocker

### Phenomenon
The spec deps file `deps/p084_solve.v` cannot be compiled because it requires non-existent libraries.

### Error
```
File "./examples/CAV/verify_20260703_11212429495_p084_solve/deps/p084_solve.v", line 73, characters 15-34:
Error: Cannot find a physical path bound to logical path base_conversion_lib.
```

### Root Cause
Line 73 of `deps/p084_solve.v`:
```coq
Require Export base_conversion_lib binary_digits_lib.
```

Neither `base_conversion_lib.v` nor `binary_digits_lib.v` exist anywhere in the repository. A search across the entire `SeparationLogic/examples/` directory and the QCP load-paths confirms these libraries are absent.

### Impact
1. The deps file `p084_solve.v` fails to compile at step 1 of the final-check dependency chain (`deps/string_bridge.v` compiles successfully, but `deps/p084_solve.v` fails).
2. The spec predicate `problem_84_spec` (line 94) depends on `base_digits` which is supposed to be provided by `base_conversion_lib`:
   ```coq
   Definition problem_84_spec (N : Z) (output : list Z) : Prop :=
     output = base_digits (decimal_digit_sum N) 2.
   ```
3. The C contract `Ensure` references `problem_84_spec(N, out_l)`, so the contract cannot be verified without this definition.
4. All downstream compilation (goal, proof_auto, proof_manual, goal_check) is blocked.

### Why annotation/proof cannot fix
- The deps directory is read-only per verify skill rules.
- The contract references `problem_84_spec` which is defined in the broken deps.
- The missing `base_digits` function is fundamental to the spec semantics.
- No annotation or proof changes can supply the missing library.

### Contract-Program relationship
The contract requires `problem_84_spec(N, out_l)` where `problem_84_spec` is defined as `out_l = base_digits(decimal_digit_sum N) 2`. Since `base_digits` is undefined, the contract semantics cannot be resolved. This is not a semantic conflict between contract and program per se, but rather an unresolvable specification definition - the contract depends on an undefined function.

### Recommended action
Return to Contract/user decision. The `base_conversion_lib` and `binary_digits_lib` libraries need to be provided in the deps directory, or the spec definition needs to be made self-contained without these external dependencies.
