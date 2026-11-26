RTE/UB audit:
- The input string contract requires a valid NUL-terminated character array with nonzero interior bytes, matching the task's `strlen` model.
- The original reference loop guard used `i * i <= n`, which can trigger signed-overflow UB on large `n` during the guard evaluation. I rewrote it to `i <= n / i`, which is equivalent for `i >= 2` and avoids overflow.
- No additional array-bounds, null-dereference, or division-by-zero issues remain under the stated precondition. After the `n < 2` early return, the loop runs only with `n >= 2`, so `n / i` is safe because `i >= 2`.

Gate results:
- `check_spec_wellformed`: still unavailable in this environment. `which check_spec_wellformed` failed, `opam exec -- which check_spec_wellformed` failed, and `opam exec -- check_spec_wellformed ../mid/humaneval/p082_prime_length.c` returned `Command not found 'check_spec_wellformed'`.
- Companion `.v`: not needed; no external Coq functional predicate was introduced.
- `gcc -fsyntax-only ../mid/humaneval/p082_prime_length.c`: passed, with the expected warning that the explicit `strlen` stub conflicts with the host compiler's builtin declaration.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/main/CAV-bench/mid/humaneval/p082_prime_length.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mbison: syntax error, unexpected PT_COLON in /tmp/wf_ynlx_6zx/p082_prime_length.c:27:24 Start to symbolic execution on program : /tmp/wf_ynlx_6zx/p082_prime_length.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/main/CAV-bench/QualifiedCProgramming/QCP_e`

## Retry-2 Fix

- Removed the forbidden verify-stage call-site annotation `/*@ where l = l, n = len */` from the `strlen` call.
- Rewrote the postcondition from a disjunction with typed existential `exists d: Z, ...` to implication form with untyped existential `exists d, ...`, which matches QCP contract syntax.
- Kept the contract predicate-first and definition-free: no external Coq spec, no companion `.v`, and no verify-stage `Inv`/`Assert`/`which implies` annotations were introduced.

The previous parse error source in the generated contract has been removed, but the real QCP `check_spec_wellformed` gate still cannot be rerun in this environment because the runner binary is missing.
