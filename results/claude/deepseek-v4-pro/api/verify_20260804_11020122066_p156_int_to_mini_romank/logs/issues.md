# Issues Report

## contract_program_mismatch_blocker

### Summary
The original function contract for `append_roman_digit` uses `With prefix cap` parameters that are instantiated via `where` clauses calling external Coq functions (`roman_thousand_list`, `roman_prefix1_list`, `roman_prefix2_list`). The symexec tool cannot evaluate these external Coq function calls in `where` clauses, preventing precondition derivation at call sites.

### Blocking Gate
- symexec fails with: `Cannot derive the precondition of function append_roman_digit for spec (null)`
- The `where` clause `prefix = roman_thousand_list(original)` provides a `list Z` value that symexec cannot evaluate
- External Coq functions in `where` clauses are not reducible by symexec during symbolic execution

### Key Error
```
fatal error: Cannot derive the precondition of function append_roman_digit for spec (null) in ...:123:4
```

### Affected Paths
- `append_roman_digit` function definition with `With prefix cap`
- Three call sites in `p156_int_to_mini_romank` using `where prefix = roman_thousand_list(original)`, `where prefix = roman_prefix1_list(original)`, `where prefix = roman_prefix2_list(original)`

### Why Annotation/Proof Cannot Fix
1. **Assert approach**: Adding `Assert` annotations before call sites to establish the `CharArray::full` state consumes local program variables (`h`, `t`, `o`, etc.), causing subsequent assignment failures
2. **where clause simplification**: Using `nil` or other expressions in `where` clause causes segfault (`nil` is not a valid C expression)
3. **Contract simplification**: Removing `With prefix cap` and changing `Require`/`Ensure` to use `CharArray::undef_seg` instead of `CharArray::full` generates semantically invalid VCs - `CharArray.full(out, pos+2, chunk)` starts at offset 0 but the function body writes to `out[pos]` at offset `pos`
4. **Forward declaration**: Adding a separate forward declaration of `append_roman_digit` does not help - the spec is found but precondition derivation still fails

### Contract vs Program Semantics
- The contract and program are semantically consistent: `append_roman_digit` appends a Roman digit chunk to an existing prefix
- The issue is purely a tool limitation: symexec cannot evaluate external Coq function calls (`roman_thousand_list`, `roman_prefix1_list`, `roman_prefix2_list`) in `where` clauses
- The `where` clause mechanism is designed for simple variable-to-variable bindings, not for function call expressions returning complex types

### Attempted Workarounds
1. Removed `With` clause and `where` clauses, simplified `Require`/`Ensure` → symexec succeeds but generates invalid VCs (CharArray.full at offset 0 vs writes at offset pos)
2. Added `Assert` with full `data_at` for all local variables → "Prefill Evaluation failed" at function call site
3. Added named spec `default_spec` → same `Cannot derive the precondition` error
4. Forward declaration of `append_roman_digit` → same error
5. Various `where` clause syntax experiments → segfault or "undeclared identifier" errors

### Recommendation
Return to Contract phase for decision. Options:
- Redesign the `append_roman_digit` contract to not require `With` parameters that need external function evaluation
- Use `CharArray::seg` instead of `CharArray::full` in the postcondition to match the function body semantics
- Provide the prefix tracking at the caller level through assertions rather than through `With`/`where` mechanism