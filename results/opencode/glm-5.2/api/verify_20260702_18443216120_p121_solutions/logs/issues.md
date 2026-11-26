# issues.md — p121_solutions verification

## Case
- Input C: `QCP_examples/CAV/verify_20260702_18443216120_p121_solutions/verify_20260702_18443216120_p121_solutions.c`
- Target function: `p121_solutions` (sum of odd elements at even positions, 0-indexed)
- Coq dir: `SeparationLogic/examples/CAV/verify_20260702_18443216120_p121_solutions`
- Bare spec deps (read-only): `deps/p121_solutions.v` (defines `sum_odd_at_even_upto`, `problem_121_pre/spec`, `sum_odd_at_even_int_range`)

## Issue 1 — symexec failed: loop had no assertion
- Phenomenon: `linux-binary/symexec` aborted with `Lack of assertions in some paths for the loop!` at the `for` loop (`p121_solutions.c:35`).
- Localization: the staged C only had the function-level `Require`/`Ensure`; the loop body `for (i = 0; i * 2 < lst_size; i++) if (lst[i*2]%2==1) s += lst[i*2];` had no `Inv Assert`.
- Fix: added a single `Inv Assert` before the `for` carrying:
  - `@pre` bridges (`lst == lst@pre`, `lst_size == lst_size@pre`) and the range `1 <= lst_size@pre && lst_size@pre < INT_MAX`,
  - `sum_odd_at_even_int_range(lv)` (carried into the loop body so the `s += lst[i*2]` overflow VC can use it),
  - the logical accumulator invariant `s == sum_odd_at_even_upto(i, lv)`,
  - the counter bound `0 <= i && 2 * i <= lst_size + 1` (the `+1` is required because for odd `lst_size` the loop exits with `2*i = lst_size + 1`; `2*i <= lst_size` would break the exit VC),
  - `IntArray::full(lst, lst_size, lv)`.
- Function contract and executable C body left unchanged (verified by the run_audit source-integrity check: contract preserved=True, executable preserved=True).

## Issue 2 — two syntax errors while writing the invariant
- `s == sum_odd_at_even_upto i lv` → bison syntax error (`unexpected PT_IDENT, expecting PT_STARSLASH`). QCP annotation syntax uses comma-separated arguments for curried Coq functions: `sum_odd_at_even_upto(i, lv)`.
- Re-ran symexec with an existing empty `*_proof_manual.v` (0 bytes left from the first failed parse) → `Warning: manual proof file not updated. file already exists`. Removed the stale empty file and re-ran symexec to regenerate all four target `.v`.

## Issue 3 — manual VC set
symexec produced 5 manual `Admitted` obligations in `p121_solutions_proof_manual.v`:
- `p121_solutions_entail_wit_1` (loop init) — closed by `pre_process` (the init `sum_odd_at_even_upto 0 lv = 0` reduces by computation).
- `p121_solutions_entail_wit_2_1` / `_2_2` (loop step, odd / even branch) — unfold `sum_odd_at_even_upto`, rewrite `Z.to_nat (i+1) = S (Z.to_nat i)` via `Z2Nat.inj_succ`, reduce the `Fixpoint` with `cbn beta iota zeta delta [sum_odd_at_even_upto_nat]` (plain `simpl` over-expands `2 * i` into a `match`), then close with `Z.eqb_refl` / `Z.eqb_neq`.
- `p121_solutions_safety_wit_10` (overflow of `s + lst[i*2]`) — instantiate `sum_odd_at_even_int_range lv` with `2*i < Zlength lv` (from `IntArray.full_Zlength` + the loop condition), bridge `sum_odd_at_even_upto i lv = s` and `Znth (2*i) lv 0 = Znth (i*2) lv 0`, then `lia`.
- `p121_solutions_return_wit_1` (exit → `problem_121_spec`) — needs the tail-zero lemma `2*i >= Zlength l -> sum_odd_at_even_upto i l = sum_odd_at_even_upto (Zlength l) l`.

## Issue 4 — return-witness tail-zero lemma
- The deps file only gives the definitions, no lemma relating `sum_odd_at_even_upto i l` to `sum_odd_at_even_upto (Zlength l) l` when the tail positions are out of range.
- Proved it as a top-level `Lemma sum_odd_at_even_upto_tail_zero` in `p121_solutions_proof_manual.v` (fully discharged, no `Admitted`/`Axiom`). Proof uses: an out-of-bounds helper `Znth m l 0 = 0` for `m >= Zlength l` (via `app_Znth2` + `app_nil_r`, avoiding list induction), a single-step lemma, and a nat-range extension lemma `Hext`, then a `le_lt_dec` case split.
- Notes on the environment:
  - `p121_solutions_goal` (transitively `int_array_strategy_goal`) shadows the `ListLib` `Zlength`; the non-negativity lemma is `Zlength_nonneg` (not `Zlength_ge_0`), and `Zlength_cons : Zlength (x::l) = Z.succ (Zlength l)`.
  - With `Z_scope` open, nat `<=`/`<` in a `forall (n m : nat), n <= m -> ...` type parse as `Z.le`/`Z.lt`; the `Hext` statement therefore uses explicit `Nat.le`/`Nat.lt`, and `Nat2Z.inj_le` lifts the nat bounds to `Z.of_nat`.
  - `%` in the C annotation (and the generated goal) is `Z.rem` (the odd-check `Z.rem x 2 == 1`).

## Final state
- `verify_20260702_18443216120_p121_solutions.c` carries the `Inv Assert`; contract and executable body identical to the staged original.
- `p121_solutions_proof_manual.v` contains 1 proved helper lemma + the 5 witness proofs, no `Admitted`, no extra `Axiom`, no forbidden top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`.
- Full QCP final-check sequence (deps → goal → proof_auto → proof_manual → goal_check) compiles clean.
- `.tmp/` probes, `.aux` artifacts removed.
