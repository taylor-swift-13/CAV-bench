Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260723_22165230966_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import base_conversion_lib.
Require Import p103_rounded_avg.
Local Open Scope sac.

(*
  Safety witness proofs for p103_rounded_avg.

  The safety witnesses check that integer operations do not overflow.
  Specifically, they check that (digits + 1) fits within the int range:
    INT_MIN <= digits + 1 <= INT_MAX
  where INT_MIN = -2147483648 and INT_MAX = 2147483647.

  From binary_count_state, we have 0 <= digits, so the lower bound is trivial.
  For the upper bound, we note that digits is bounded by the number of binary
  digits of 'orig', which itself is bounded by 31 for any int-sized value.
  Therefore digits + 1 <= 32 < INT_MAX = 2147483647.
*)

Lemma base_digits_pos_length_lt_INT_MAX : forall n,
  n <= 2147483647 ->
  Zlength (base_digits_pos n 2) < 2147483647.
Proof.
  intros n Hn.
  unfold base_digits_pos.
  destruct (Z.leb_spec n 0).
  { rewrite Zlength_nil. lia. }
  (* n > 0 *)
  assert (Hpos : 0 < n) by lia.
  clear H.
  (* We prove by well-founded induction on n *)
  revert n Hn Hpos.
  apply (well_founded_ind (Zwf.Zwf_well_founded 0)).
  intros n0 IH Hn Hpos.
  rewrite (base_digits_equation n0 2).
  destruct (Z.leb_spec 2 1); [lia|].
  destruct (Z.leb_spec n0 0); [lia|].
  destruct (Z.ltb_spec n0 2).
  - rewrite Zlength_cons, Zlength_nil. lia.
  - rewrite Zlength_app.
    assert (Hdiv_bound : n0 / 2 <= 2147483647) by lia.
    assert (Hdiv_pos : 0 < n0 / 2).
    { apply Z.div_pos; lia. }
    assert (Hdiv_lt : n0 / 2 < n0).
    { apply Z.div_lt; lia. }
    rewrite IH (n0 / 2); auto.
    rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Proof.
  unfold p103_rounded_avg_safety_wit_16.
  intros m_pre n_pre t digits out i total orig num.
  entailer!.
  unfold binary_count_state, base_count_state in H4.
  destruct H4 as [[Ht_nonneg Hdigits_nonneg] Heq].
  - (* goal 1: -2147483648 <= digits + 1 *)
    lia.
  - (* goal 2: digits + 1 <= 2147483647 *)
    assert (Hdigits_bound : digits <= Zlength (base_digits_pos orig 2)).
    { lia. }
    assert (Hlen_bound : Zlength (base_digits_pos orig 2) < 2147483647).
    { apply base_digits_pos_length_lt_INT_MAX. apply store_int_range in H0. lia. }
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Proof.
  unfold p103_rounded_avg_safety_wit_20.
  intros m_pre n_pre t digits out i total orig num.
  entailer!.
  unfold binary_count_state, base_count_state in H4.
  destruct H4 as [[Ht_nonneg Hdigits_nonneg] Heq].
  - (* goal 1: -2147483648 <= digits + 1 *)
    lia.
  - (* goal 2: digits + 1 <= 2147483647 *)
    assert (Hdigits_bound : digits <= Zlength (base_digits_pos orig 2)).
    { lia. }
    assert (Hlen_bound : Zlength (base_digits_pos orig 2) < 2147483647).
    { apply base_digits_pos_length_lt_INT_MAX. apply store_int_range in H0. lia. }
    lia.
Qed.