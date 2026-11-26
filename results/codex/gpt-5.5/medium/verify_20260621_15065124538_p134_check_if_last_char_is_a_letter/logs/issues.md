# Issues

- Symexec initially generated `p134_check_if_last_char_is_a_letter_proof_manual.v` with 10 admitted return witnesses.
- The manual proof obligations were pure return-spec cases plus unchanged `CharArray.full` ownership.
- First proof attempt exposed an index-normalization issue: branch facts used `retval - 1` / `retval - 2`, while `problem_134_spec` uses `Zlength l - 1` / `Zlength l - 2`.
- Fixed by rewriting generated `Znth` facts over `l ++ [0]` with `app_Znth1`, then explicitly replacing `Zlength l - k` with `retval - k` using `retval = len` and `Zlength l = len`.
- Coq syntax/proof robustness issue: anonymous `intro _.` and comparison-orientation-specific goal matches were replaced with named intros and direct goal index rewrites.

## Final Status

- Symexec: passed.
- Dependency compile: passed.
- Goal compile: passed.
- Proof auto compile: passed.
- Proof manual compile: passed with all 10 return witnesses proved.
- Goal check compile: passed.
- Audit: `proof_manual.v` contains no `Admitted`, `Axiom`, helper definitions, or forbidden top-level declarations.
