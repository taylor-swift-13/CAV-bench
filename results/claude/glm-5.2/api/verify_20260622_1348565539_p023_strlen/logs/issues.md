# Issues

## Annotation placement
- Initial `Inv Assert` was placed between `while (1)` and `{`. symexec rejected with
  `fatal error: Expected loop after loop invariant.`
- Fix: moved `/*@ Inv Assert ... */` to immediately before the `while (1)` header
  (matching the placement style used in `QCP_examples/QCP_demos_LLM/chars.c` for `for`-loops).

## Manual obligations
Two manual VCs were emitted in `p023_strlen_proof_manual.v`:

1. `proof_of_p023_strlen_entail_wit_2` — needs to show `i + 1 <= n` after the loop body
   advances. Key reasoning: if `i = n`, then `Znth i (l ++ [0]) 0 = 0` via
   `app_Znth2` + `Zlength l = n`, contradicting the loop-continuation premise
   `Znth i (l ++ [0]) 0 <> 0`. Discharged with `app_Znth2` and `entailer!`.

2. `proof_of_p023_strlen_return_wit_1` — needs to show `i = n` and
   `problem_23_spec l i` at break. Key reasoning: if `i < n`, then
   `Znth i (l ++ [0]) 0 = Znth i l 0` (via `app_Znth1` and `Zlength l = n`)
   and the precondition gives `Znth i l 0 <> 0`, contradicting the break premise
   `Znth i (l ++ [0]) 0 = 0`. After `i = n`, `problem_23_spec l i` unfolds to
   `i = Zlength l`, immediate from `Zlength l = n`.

## References used
- `QCP_examples/QCP_demos_LLM/chars.c` (Inv Assert placement, `CharArray::*` predicates)
- `QCP_examples/QCP_demos_LLM/char_array_def.h` (predicate signatures)
- `QCP_examples/QCP_demos_LLM/char_array.strategies` (rule set, esp. id 1)
- `QCP_examples/LLM_bench/Engineering/string/strlen.c` (high-level loop pattern)
- `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v` (proof idioms with `app_Znth1`/`app_Znth2`, `Z_lt_ge_dec`)
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v` (CharArray proof patterns)
