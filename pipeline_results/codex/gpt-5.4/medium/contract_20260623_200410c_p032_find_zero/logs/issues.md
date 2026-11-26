1. The raw reference implementation uses `double* xs`, but this contract keeps the coefficient buffer as `int* xs` so it can use the existing builtin `IntArray::full` resource model. This is a conservative narrowing of the raw signature and should be revisited only if the workflow gains a verified floating-point array predicate.
2. Attempt 1 failed because `R` was exposed directly in the C-side `Extern Coq` declarations. Attempt 2 failed because `double` expressions (`fp64`) were still being passed to `Z`-typed predicates.
3. Attempt 3 fixes the type boundary by declaring all double-facing semantic symbols over `fp64` in `../mid/humaneval/p032_find_zero.c`, while moving the mathematical model into the definition-only companion `../mid/humaneval/p032_find_zero.v` with `Definition fp64 := R`.
4. The companion `.v` now defines `he_pow_spec`, `he_fabs_spec`, `he_poly_value`, `he_poly_within_tol`, `he_has_real_root`, and `he_newton_safe_from_zero` without `Axiom`, `Parameter`, `Hypothesis`, `Conjecture`, `Admitted`, `admit`, or `Abort`.
5. RTE/UB audit:
   - `IntArray::full(xs, xs_size, coeffs)` plus `Zlength(coeffs) == xs_size` supplies the array ownership and bounds model for all `xs[i]` reads.
   - `2 <= xs_size && xs_size <= INT_MAX` and `xs_size % 2 == 0` preserve the raw input side conditions.
   - `coeffs[xs_size - 1] != 0` excludes the degenerate all-zero highest-degree case from the stated domain.
   - `he_newton_safe_from_zero(coeffs)` is kept explicitly to rule out division-by-zero / non-convergent Newton iterations from the function's admitted input space.
6. Local gates after the attempt-3 edits:
   - `coqc ../mid/humaneval/p032_find_zero.v`: pass
   - `gcc -I ../mid/humaneval -fsyntax-only ../mid/humaneval/p032_find_zero.c`: pass
   - Static shape audit on `../mid/humaneval/p032_find_zero.c` and `../mid/humaneval/p032_find_zero.v`: no `Inv Assert`, `Assert`, `which implies`, `Axiom`, `Hypothesis`, `Parameter`, `Conjecture`, `Admitted`, `admit`, or `Abort`
7. The exact runner `check_spec_wellformed` / `symexec` wellformed gate is still not callable from this terminal environment, so this workspace remains pending runner-side confirmation even though the concrete attempt-2 `fp64`/`Z` mismatch has been removed from the generated files.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/C/CAV/mid/humaneval/p032_find_zero.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mbison: syntax error, unexpected PT_COLON, expecting PT_COLONCOLON in /tmp/wf_025s00s0/p032_find_zero.c:10:22 Start to symbolic execution on program : /tmp/wf_025s00s0/p032_find_zero.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/C/CAV/QualifiedCProgram`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_200410c_p032_find_zero/logs/agent_stderr_20260623_203345.log`
- Detail: `external agent run exceeded remaining timeout budget of 24 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_200410c_p032_find_zero/logs/agent_stderr_20260623_203345.log`
- Detail: `external agent run exceeded remaining timeout budget of 24 seconds`
