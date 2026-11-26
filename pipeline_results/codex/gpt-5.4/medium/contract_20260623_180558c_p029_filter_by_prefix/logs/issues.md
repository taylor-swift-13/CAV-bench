Issue 1: the raw example `{"abc", "bcd", "cde", "vector"}, "a" -> {"abc", "vector"}` conflicts with both the English statement ("start with a given prefix") and the provided reference implementation (`strncmp(..., prefix, plen) == 0`). This contract continues to follow the statement plus reference implementation, so `"vector"` is not treated as a match for prefix `"a"`.

Issue 2: attempt 1 failed the runner wellformed gate before symexec started. This retry removes the inline `where` clause on `strlen`, rewrites the struct-return postcondition from `__return.data` / `__return.size` to `(__return -> data)` / `(__return -> size)`, and stages result writes through local `out_data` / `out_size` instead of `out.data[out.size]`. Those changes target the previously reported parser-side rvalue/address failure.

Issue 3: the success postcondition now preserves ownership of the full allocated pointer array of length `strings_size`. The filtered output pointers are exposed as the written prefix, while the unwritten tail remains existentially abstract.

Issue 4: the contract models input string bodies with a separating `StringPool` predicate. That excludes overlapping / aliased input string bodies, and also excludes `prefix` aliasing one of the input strings, even though the concrete C implementation only reads them.

Issue 5: local validation succeeded for the checks available in this environment:
- `gcc -fsyntax-only ../mid/humaneval/p029_filter_by_prefix.c` passed, with only the expected builtin `strlen` warning.
- `coqc` on `../mid/humaneval/p029_filter_by_prefix.v` passed with the repository `_CoqProject` loadpath flags.
- `../mid/humaneval/p029_filter_by_prefix.c` contains no `Inv`, `Assert`, `which implies`, or `where` annotations.
- `../mid/humaneval/p029_filter_by_prefix.v` contains no `Axiom`, `Hypothesis`, `Parameter`, `Variable`, `Conjecture`, `Admitted`, `admit`, or `Abort`.

Issue 6: the exact runner command `check_spec_wellformed` is still not available in the current environment, so the external wellformed gate could not be re-executed locally after the rewrite.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/C/CAV/mid/humaneval/p029_filter_by_prefix.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mbison: syntax error, unexpected PT_STARSLASH, expecting PT_RPAREN or PT_COLON in /tmp/wf_5ntzf3ph/p029_filter_by_prefix.c:62:2 Start to symbolic execution on program : /tmp/wf_5ntzf3ph/p029_filter_by_prefix.c Start to parse strategies file int_array File Path: /home/yangfp/CA`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_180558c_p029_filter_by_prefix/logs/agent_stderr_20260623_182951.log`
- Detail: `external agent run exceeded remaining timeout budget of 367 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_180558c_p029_filter_by_prefix/logs/agent_stderr_20260623_182951.log`
- Detail: `external agent run exceeded remaining timeout budget of 367 seconds`
