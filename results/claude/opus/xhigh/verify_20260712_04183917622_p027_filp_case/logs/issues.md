# issues.md — verify_20260712_04183917622_p027_filp_case

Target function: `p027_filp_case` (flip case of each character in a C string).

## Approach summary

- Only a verification annotation was added: a loop `Inv Assert` for the `for` loop.
  The function contract (`Require`/`Ensure`) and the C body are unchanged.
- The loop invariant uses a **predicate-first, existential-pointwise** representation of the
  written prefix (the DSL does not support `List.map`, so no `map flip_char` in annotations):

  ```
  exists pl,
    0 <= i && i <= n && n == len && str == str@pre &&
    Zlength(l) == len && char_range(l) &&
    (forall k, 0<=k<len => Znth(k,l,0) != 0) &&
    Zlength(pl) == i &&
    (forall k, 0<=k<i => Znth(k,pl,0) == flip_char(Znth(k,l,0))) &&
    CharArray::full(str, len+1, app(l, cons(0,nil))) *
    CharArray::full(out, i, pl) *
    CharArray::undef_seg(out, i, n+1)
  ```

  The invariant keeps the constant facts (`char_range`, `Zlength l = len`, non-zero chars)
  because entering a loop with an `Inv Assert` replaces the pre-loop state.

## Reference examples consulted

- C / annotation style for undef char-array write loops:
  `QCP_examples/QCP_demos_LLM/chars.c`, `test_write*.c` (esp. `test_write.c`, `test_write6.c`, `test_write28.c`).
- Proof tactics for char-array write loops:
  `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
  (`pre_process`, `Exists`, `split_pure_spatial`, `cancel`, `split_pures`,
   `dump_pre_spatial`, `CharArray.undef_full_to_undef_seg`, `full_empty`, `undef_seg_empty`).
- Whole-proof tactic reference: `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`.
- Library lemmas: `signed_last_nbits_eq`, `signed_Lastnbits_range` (`SeparationLogic/SeparationLogic/IntLib.v`);
  `Zlength_app`, `app_Znth1`, `app_Znth2` (`SeparationLogic/listlib/General/Length.v`);
  `Znth`/`sublist` (`SeparationLogic/listlib/Base/Positional.v`);
  `ascii_nat_embedding`, `nat_ascii_embedding` (Coq stdlib `Strings/Ascii.v`).

## Generated obligations (all discharged in proof_manual.v)

- `entail_wit_1`  : loop initialization (i = 0, empty written prefix).
- `entail_wit_2_1..2_5` : 5 symbolic paths through the case-flip `if/else-if`
  (non-letter in [91,96]; ≥123; <65; upper [65,90] → +32; lower [97,122] → −32).
  Note the ≥123 and <65 paths write `signed_last_nbits(d,8)`; `char_range` gives `0<=d<=127`
  so `signed_last_nbits d 8 = d` via `signed_last_nbits_eq`.
- `return_wit_1` : after `out[n]=0`, instantiate `out_l := pl` and prove the `Ensure`.

## Real issues encountered and resolved

1. **Ascii/Z bridge is the substantive proof.** `problem_27_spec` is stated over
   `string_of_list`, `String.get`, `IsLow/IsUp/Upper/Lower` (ascii/nat level), while the
   program and `flip_char` are at the `Z` level. Proved helper lemmas:
   - `length_string_of_list`, `get_string_of_list_nth`/`get_string_of_list` (by induction),
   - `nat_of_ascii_of_Z`, `IsLow_iff`, `IsUp_iff` (via `nat_ascii_embedding`, `0<=x<=127`),
   - `flip_spec_pointwise : char_range l -> Zlength ol = Zlength l ->
      (pointwise Znth ol = flip_char Znth l) -> problem_27_spec l ol`.

2. **`List.map` not usable in the annotation DSL.** Resolved by the existential-pointwise
   invariant + helper `pointwise_extend` (append one element to the flipped prefix).

3. **Scope collision.** Under `string_scope`, `97 <=? c` parsed with the wrong scope
   ("97 has type Z while expected string"). Fixed by writing comparisons as explicit
   `Z.leb` in the flip helpers.

4. **`get_string_of_list` induction.** A direct `Znth`-based induction stalled because
   `simpl` pre-reduced `Z.of_nat (S j)`, defeating `Nat2Z.id`. Split into a clean
   `nth`-based lemma (`get_string_of_list_nth`) plus a one-line `Znth`→`nth` bridge.

5. **`subst i` picked the wrong equation in `return_wit_1`.** With both `Zlength pl = i`
   and `i = len` in scope, `subst i` substituted `i := Zlength pl`, so `cancel` on
   `CharArray.full out (len+1) ...` failed. Fixed by asserting `i = len`, deriving
   `Zlength pl = len`/pointwise-over-`len` first, then `rewrite Hilen` to normalize the
   goal to `len` before `Exists`/`cancel`.

6. **Empty `undef_seg` at return.** `CharArray.undef_seg out (len+1) (len+1)` must vanish;
   cancelled the two full arrays, then `rewrite CharArray.undef_seg_empty` + `derivable1_refl`.

## Final compile

`symexec` succeeded, then dependency-ordered `coqc`:
`deps/string_bridge → deps/p027_filp_case → goal → proof_auto → proof_manual → goal_check`
all exit 0. `proof_manual.v` contains no `Admitted`, no `admit`, and no additional `Axiom`.
`goal_check.v` (the `VC_Correct` module bundling proof_auto + proof_manual) compiles.
