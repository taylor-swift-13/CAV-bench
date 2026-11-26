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
From SimpleC.EE.CAV.verify_20260627_16581023225_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  unfold pile_int_range in H10.
  pose proof (H10 i ltac:(lia)).
  entailer!.
Qed. 

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
  unfold pile_int_range in H10.
  pose proof (H10 i ltac:(lia)).
  entailer!.
Qed. 

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process; subst n_pre.
  Exists (@nil Z).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 n0).
  2: { lia. }
  rewrite (IntArray.seg_empty retval_2 0 0).
  rewrite (IntArray.undef_seg_empty retval_2 0).
  entailer!.
Qed. 

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists (l_2 ++ (n_pre + 2 * i) :: nil).
  entailer!.
  - intros k [? ?].
    destruct (Z_lt_dec k i).
    + rewrite app_Znth1 by lia.
      apply H8; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia.
      replace (i - Zlength l_2) with 0 by lia.
      reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed. 

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  subst n_pre.
  assert (Hi0 : i = n0) by lia.
  subst i.
  assert (Hi : Zlength l = n0) by lia.
  Exists l n0 data_2.
  rewrite Hi.
  sep_apply (IntArray.seg_to_full data_2 0 n0 l).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (n0 - 0) with n0 by lia.
  rewrite (IntArray.undef_seg_empty data_2 n0).
  assert (Hmake_len : Zlength (make_pile n0) = n0).
  { unfold make_pile.
    rewrite Zlength_correct, length_map, Zseq_length, Z2Nat.id by lia.
    reflexivity. }
  assert (Hmake_nth : forall k : Z,
             0 <= k < n0 -> Znth k (make_pile n0) 0 = n0 + 2 * k).
  { intros k Hk.
    unfold make_pile.
    unfold Znth.
    rewrite (map_nth_len Z Z (fun i0 : Z => n0 + 2 * i0)
               (Zseq 0 (Z.to_nat n0)) (Z.to_nat k) 0 0).
    - rewrite Zseq_nth by (apply Z2Nat.inj_lt; lia).
      rewrite Z2Nat.id by lia.
      lia.
    - rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia. }
  assert (Hl_make : l = make_pile n0).
  { apply (list_eq_nth Z l (make_pile n0) 0).
    - apply Nat2Z.inj.
      rewrite <- !Zlength_correct.
      lia.
    - intros n Hn.
      specialize (H8 (Z.of_nat n)).
      specialize (Hmake_nth (Z.of_nat n)).
      assert (Hk : 0 <= Z.of_nat n < n0) by
        (rewrite Zlength_correct in Hi; lia).
      specialize (H8 ltac:(lia)).
      specialize (Hmake_nth Hk).
      unfold Znth in H8, Hmake_nth.
      rewrite Nat2Z.id in H8, Hmake_nth.
      congruence. }
  subst l.
  entailer!.
  unfold problem_100_spec.
  repeat split; try lia.
  apply Hmake_nth.
Qed. 
