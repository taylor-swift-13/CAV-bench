# Issues Log — p048_is_palindrome

## Case Summary
- **Function**: `p048_is_palindrome` — checks if a C string is a palindrome using two-pointer technique
- **Proof type**: direct proof
- **Spec**: `problem_48_spec(l, output) = bool_of(output) = true <-> palindrome(l)`, where `palindrome(l)` checks symmetric character equality

## Issue 1: Missing loop invariant (symexec failure)
- **Symptom**: `symexec` failed with `Error: Lack of assertions in some paths for the loop!` at the `while (i < j)` loop
- **Root cause**: The C file had function-level `Require`/`Ensure` but no `Inv Assert` for the two-pointer palindrome loop
- **Fix**: Added loop invariant capturing:
  - `text == text@pre` (pointer bridge)
  - `Zlength(l) == n` (list length binding, needed for palindrome spec connection)
  - `0 <= i && 0 <= j && i + j == n - 1` (two-pointer relation and bounds)
  - `forall k, 0 <= k < n -> Znth(k, l, 0) != 0` (non-zero element fact, needed for Ensure)
  - `forall k, 0 <= k < i -> Znth(k, l, 0) == Znth(n - 1 - k, l, 0)` (checked-prefix palindrome property)
  - `CharArray::full(text, n + 1, app(l, cons(0, nil)))` (memory resource)

## Issue 2: Initial invariant missing facts needed by return VCs
- **Symptom**: First version of invariant lacked `Zlength(l) == n` and `forall k, 0 <= k < n -> Znth k l 0 <> 0`
- **Root cause**: Return VCs (return_wit_1, return_wit_2) need `Zlength l = n` to connect invariant's `n - 1 - k` to palindrome's `Zlength l - 1 - k`, and the non-zero element fact for the Ensure
- **Fix**: Added both facts to the invariant; re-ran symexec to regenerate VCs

## Manual VC Proofs (4 obligations)
1. **entail_wit_2** (loop step): Given `text[i] == text[j]` and invariant, prove invariant with `i+1, j-1`. Key: use `app_Znth1` to connect array reads to list access, split `k < i+1` into `k < i` (from H6) and `k = i` (from the equality).
2. **return_wit_1** (return 1 after loop): Given `i >= j` and invariant, prove `palindrome(l)`. Key: from `i >= j` and `i + j = n-1`, derive `i >= (n-1)/2`; any `k < n-1-k` satisfies `k < i`, so H5 gives the equality.
3. **return_wit_2** (return 0, mismatch): Given `text[i] != text[j]` and `i < j`, prove `~palindrome(l)`. Key: instantiate palindrome with `k = i`, use `app_Znth1` to convert array mismatch to list mismatch, derive contradiction.
4. **return_wit_3** (return 1, empty string `n = 0`): Given `n = 0`, prove `palindrome(l)`. Key: vacuously true since `forall k, 0 <= k < 0 -> ...`.

## Reference examples consulted
- `QCP_examples/QCP_demos_LLM/sortArray.c` — loop invariant structure with `exists` and `@pre` bridges
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — predicate-first annotation style
- `QCP_examples/QCP_demos_LLM/chars.c` — CharArray annotation patterns
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v` — proof tactic patterns (pre_process, split_pure_spatial, cancel, split_pures, dump_pre_spatial)

## Key lemma used
- `app_Znth1` from AUXLib ListLib: `forall {A} (d : A) (l l' : list A) (i : Z), 0 <= i < Zlength l -> Znth i (l ++ l') d = Znth i l d`

## No blockers encountered
- No contract_program_mismatch_blocker
- All VCs semantically provable with correct annotation
