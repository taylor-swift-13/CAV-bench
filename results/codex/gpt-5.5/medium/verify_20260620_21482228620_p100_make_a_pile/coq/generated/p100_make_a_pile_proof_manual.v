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
From SimpleC.EE.CAV.verify_20260620_21482228620_p100_make_a_pile Require Import p100_make_a_pile_goal.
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
  unfold p100_make_a_pile_safety_wit_3.
  intros n0 data out i.
  Intros_p Hi_lt.
  Intros_p Hi0.
  Intros_p Hile.
  Intros_p Hout.
  Intros_p Hdata.
  Intros_p Hn_pos.
  Intros_p Hn_max.
  Intros_p Hpre.
  Intros_p Hrange.
  split_pures; dump_pre_spatial;
    pose proof (Hrange i ltac:(lia)) as [? ?]; lia.
Qed. 

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  unfold p100_make_a_pile_safety_wit_4.
  intros n0 data out i.
  Intros_p Hi_lt.
  Intros_p Hi0.
  Intros_p Hile.
  Intros_p Hout.
  Intros_p Hdata.
  Intros_p Hn_pos.
  Intros_p Hn_max.
  Intros_p Hpre.
  Intros_p Hrange.
  split_pures; dump_pre_spatial;
    pose proof (Hrange i ltac:(lia)) as [? ?]; lia.
Qed. 

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  change (sublist 0 0 (make_pile n0)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n0).
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  assert (Hmake_len : Zlength (make_pile n0) = n0).
  {
    unfold make_pile.
    rewrite Zlength_correct.
    rewrite length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hmake_i : Znth i (make_pile n0) 0 = n0 + 2 * i).
  {
    unfold make_pile.
    rewrite (Znth_indep
      (map (fun i0 : Z => n0 + 2 * i0) (Zseq 0 (Z.to_nat n0)))
      i 0 (n0 + 2 * 0)).
    - unfold Znth.
      change (n0 + 2 * 0) with ((fun i0 : Z => n0 + 2 * i0) 0).
      rewrite map_nth.
      rewrite Zseq_nth by lia.
      rewrite Z2Nat.id by lia.
      lia.
    - rewrite Zlength_correct.
      rewrite length_map, Zseq_length.
      lia.
  }
  assert (Hprefix :
    sublist 0 (i + 1) (make_pile n0) =
    sublist 0 i (make_pile n0) ++ (n0 + 2 * i) :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i (make_pile n0)) by lia.
    rewrite (sublist_single 0 i (make_pile n0)) by lia.
    rewrite Hmake_i.
    reflexivity.
  }
  rewrite <- Hprefix.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (sublist 0 (i + 1) (make_pile n0))).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  unfold p100_make_a_pile_return_wit_1.
  intros n0 data_2 out i.
  Intros_p Hge.
  Intros_p Hi0.
  Intros_p Hile.
  Intros_p Hout.
  Intros_p Hdata.
  Intros_p Hn_pos.
  Intros_p Hn_max.
  Intros_p Hpre.
  Intros_p Hrange.
  assert (Hi : i = n0) by lia.
  subst i.
  assert (Hmake_len : Zlength (make_pile n0) = n0).
  {
    unfold make_pile.
    rewrite Zlength_correct.
    rewrite length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hmake_Znth :
    forall j, 0 <= j < n0 -> Znth j (make_pile n0) 0 = n0 + 2 * j).
  {
    intros j Hj.
    unfold make_pile.
    rewrite (Znth_indep
      (map (fun i0 : Z => n0 + 2 * i0) (Zseq 0 (Z.to_nat n0)))
      j 0 (n0 + 2 * 0)).
    - unfold Znth.
      change (n0 + 2 * 0) with ((fun i0 : Z => n0 + 2 * i0) 0).
      rewrite map_nth.
      rewrite Zseq_nth by lia.
      rewrite Z2Nat.id by lia.
      lia.
    - rewrite Zlength_correct.
      rewrite length_map, Zseq_length.
      lia.
  }
  assert (Hspec : problem_100_spec n0 (make_pile n0)).
  {
    unfold problem_100_spec.
    repeat split.
    - unfold problem_100_pre in Hpre. exact Hpre.
    - exact Hmake_len.
    - intros j Hj. apply Hmake_Znth. exact Hj.
  }
  rewrite (sublist_self (make_pile n0) n0) by exact (eq_sym Hmake_len).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n0 (make_pile n0)).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  rewrite Z.sub_0_r.
  Exists (make_pile n0) n0 data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 n0 (make_pile n0)).
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed. 
