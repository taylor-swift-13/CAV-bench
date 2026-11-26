Semantic modeling note: replaced raw `malloc` calls with task-local allocator stubs `malloc_ptr_array` and `malloc_char_buffer`, each specified as returning writable memory for the requested length. This removes underspecified OOM / partial-construction behavior from the contract model while preserving the intended HumanEval semantics of returning all prefixes.

QCP compatibility note: rewrote the target interface from by-value `StrArray` return to the verification-friendly pair `char **p014_all_prefixes(char *str, int *out_size)`. The previous attempt failed the wellformed gate with `Cannot take the address of an rvalue`, which is consistent with QCP rejecting the by-value struct-return path used in the original C sketch. The new contract preserves the same observable result: returned pointer array plus returned size.

Semantic-preserving rewrite: replaced `memcpy(out.data[i], str, i + 1)` with an explicit inner copy loop plus trailing `0` write so the contract stays within builtin array/string predicates.

RTE/UB audit:
- `strlen` precondition requires a valid zero-terminated byte string with no embedded zero in the logical payload.
- The target function strengthens the source bound to `n < INT_MAX - 1`, which prevents signed overflow for `i + 1`, `i + 2`, and `n + 1`, and also makes every `malloc_char_buffer(i + 2)` call satisfy its stub precondition.
- The task-local allocator stubs require `0 <= n < INT_MAX`, so requested buffer lengths stay in range.
- `store(out_size, old_size)` in the precondition guarantees that writing `*out_size = len` is well-defined and disjoint from the source string resource.
- The copy loop only reads `str[j]` for `0 <= j <= i < len`, so all source reads stay within the source string payload / terminator boundary.

Tooling note:
- Host `cc -fsyntax-only` reports the expected builtin-name warning for the explicit `strlen` stub; this does not affect the QCP contract form requested by the task.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `../mid/humaneval/p014_all_prefixes.c`
- Detail: previous wellformed run reported `Cannot take the address of an rvalue` while starting symexec on `p014_all_prefixes.c`.

Fixes applied for retry attempt 2:
- removed the by-value struct return from the contract surface and replaced it with an out-parameter for the size;
- removed the call-site `where` annotation so the contract C contains only function-level `Require` / `Ensure`;
- kept bare root includes and definition-only companion Coq.

Local validation after the retry edit:
- `cc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p014_all_prefixes.c`: pass, with the expected `strlen` builtin-name warning only.
- `coqc $(tr '\n' ' ' < _CoqProject) ../mid/humaneval/p014_all_prefixes.v`: pass.
- official `check_spec_wellformed`: not locally callable from the current shell environment because the runner executable is not exposed on `PATH`.
