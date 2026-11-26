Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_11490625811_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p100_make_a_pile.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma make_pile_Zlength : forall n, 0 <= n -> Zlength (make_pile n) = n.
Proof.
  intros n Hn.
  unfold make_pile.
  rewrite Zlength_correct, map_length, Zseq_length.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma Znth_make_pile : forall n i d,
  0 <= i < n -> Znth i (make_pile n) d = n + 2 * i.
Proof.
  intros n i d Hi.
  unfold make_pile.
  unfold Znth.
  replace (nth (Z.to_nat i) (map (fun i0 : Z => n + 2 * i0) (Zseq 0 (Z.to_nat n))) d)
    with (nth (Z.to_nat i) (map (fun i0 : Z => n + 2 * i0) (Zseq 0 (Z.to_nat n))) (n + 2 * 0)).
  - rewrite (map_nth (fun i0 : Z => n + 2 * i0) (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat i)).
    rewrite Zseq_nth.
    + lia.
    + apply Nat2Z.inj_lt.
      repeat rewrite Z2Nat.id by lia.
      lia.
  - apply nth_indep.
    rewrite map_length, Zseq_length.
    apply Nat2Z.inj_lt.
    repeat rewrite Z2Nat.id by lia.
    lia.
Qed.

Lemma make_pile_spec : forall n,
  problem_100_pre n -> problem_100_spec n (make_pile n).
Proof.
  intros n Hpre.
  unfold problem_100_pre in Hpre.
  unfold problem_100_spec.
  split; [lia|].
  split.
  - apply make_pile_Zlength; lia.
  - intros i Hi. apply Znth_make_pile; lia.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; unfold pile_int_range in H5; specialize (H5 i ltac:(lia)); lia.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; unfold pile_int_range in H5; specialize (H5 i ltac:(lia)); lia.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  assert (Hseg_eq :
    sublist 0 i (make_pile n0) ++ (n0 + 2 * i) :: nil =
    sublist 0 (i + 1) (make_pile n0)).
  { rewrite (sublist_split 0 (i + 1) i (make_pile n0)) by (try rewrite make_pile_Zlength; unfold problem_100_pre in *; lia).
    rewrite (sublist_single 0 i (make_pile n0)) by (rewrite make_pile_Zlength; unfold problem_100_pre in *; lia).
    rewrite Znth_make_pile by lia.
    reflexivity. }
  rewrite Hseg_eq.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_3 : p100_make_a_pile_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full data 0 n0 (sublist 0 n0 (make_pile n0))).
  simpl.
  replace (data + 0) with data by lia.
  replace (n0 - 0) with n0 by lia.
  rewrite sublist_self by (symmetry; apply make_pile_Zlength; unfold problem_100_pre in H4; lia).
  split_pure_spatial.
  - cancel (IntArray.full data n0 (make_pile n0)).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  Exists (make_pile n0) n0 data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 n0 (make_pile n0)).
    cancel.
  - split_pures; dump_pre_spatial; try reflexivity; auto.
    + symmetry. apply make_pile_Zlength. unfold problem_100_pre in H1. lia.
    + apply make_pile_spec. exact H1.
Qed.
