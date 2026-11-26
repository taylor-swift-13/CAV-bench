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
From SimpleC.EE.CAV.verify_20260624_0234353914_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p088_sort_array.
Local Open Scope sac.

Ltac solve_pures :=
  try dump_pre_spatial;
  try assumption;
  try lia;
  try (simpl; reflexivity);
  try reflexivity;
  try (cbn; reflexivity).

Lemma Zlength_reverse_step_helper : forall (size i : Z) (l : list Z),
  Zlength (reverse_step size i l) = Zlength l.
Proof. intros. unfold reverse_step. rewrite Zlength_replace_Znth. rewrite Zlength_replace_Znth. reflexivity. Qed.

Lemma Zlength_reverse_loop_nat_helper : forall (size : Z) (n : nat) (l : list Z),
  Zlength (reverse_loop_nat size n l) = Zlength l.
Proof. intros. induction n; simpl. - reflexivity. - rewrite Zlength_reverse_step_helper. exact IHn. Qed.

Lemma Zlength_reverse_loop_helper : forall (size i : Z) (l : list Z),
  Zlength (reverse_loop size i l) = Zlength l.
Proof. intros. unfold reverse_loop. apply Zlength_reverse_loop_nat_helper. Qed.

Lemma proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Proof.
  pre_process.
  match goal with H : sort_array_input_range _ |- _ => destruct H as [Hrange Hsum] end.
  assert (Hlen : 0 < Zlength input_l) by lia.
  specialize (Hsum Hlen).
  split_pures.
  - dump_pre_spatial.
    assert (Hidx : array_size_pre - 1 = Zlength input_l - 1) by lia.
    rewrite <- Hidx in Hsum. exact Hsum.
  - dump_pre_spatial.
    assert (0 <= Znth 0 input_l 0) by (apply (Hrange 0); lia).
    assert (0 <= Znth (array_size_pre - 1) input_l 0) by (apply (Hrange (array_size_pre - 1)); lia).
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Proof.
  pre_process. Exists (nil : list Z). Exists input_l.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 array_size_pre).
    sep_apply_r_atomic (proj2 (IntArray.seg_empty retval_2 0 0)).
    entailer!.
  - split_pures; solve_pures.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_2 : p088_sort_array_entail_wit_2.
Proof.
  pre_process.
  destruct l2_2 as [|h l2'].
  - exfalso.
    rewrite H9 in H7.
    rewrite Zlength_app in H7.
    rewrite Zlength_nil in H7.
    rewrite <- H10 in H7.
    lia.
  - Exists (app l1_2 (cons (Znth i input_l 0) nil)). Exists l2'.
    entailer!.
    try split_pures.
    all: try dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (simpl; reflexivity).
    all: try reflexivity.
    all: try (cbn; reflexivity).
    all: try (simpl; rewrite <- H10; lia).
    all: try (cbn; rewrite <- H10; lia).
    all: try (rewrite <- H10; simpl; lia).
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; rewrite <- H10; lia).
    assert (Hi : Znth i input_l 0 = h).
    { rewrite H9. rewrite H10.
      assert (Hl2 : 0 < Zlength (h :: l2')).
      { rewrite Zlength_cons. pose proof (Zlength_nonneg l2'). lia. }
      rewrite app_Znth2 by lia.
      replace (Zlength l1_2 - Zlength l1_2) with 0 by lia.
      simpl. reflexivity. }
    rewrite Hi. rewrite H9. rewrite <- (app_assoc l1_2 (cons h nil) l2'). simpl. reflexivity.
Qed.

Lemma seg_0_to_full : forall (x : Z) (hi : Z) (l : list Z),
  IntArray.seg x 0 hi l |-- IntArray.full x hi l.
Proof.
  intros.
  pose proof (IntArray.seg_to_full x 0 hi l) as H.
  rewrite Z.mul_0_l in H.
  rewrite Z.add_0_r in H.
  rewrite Z.sub_0_r in H.
  exact H.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_3 : p088_sort_array_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = array_size_pre) by lia.
  rewrite Hi in *.
  assert (Hl2 : Zlength l2 = 0).
  { assert (Hlen : Zlength input_l = Zlength l1 + Zlength l2)
      by (rewrite H9; rewrite Zlength_app; reflexivity).
    rewrite <- H7 in Hlen. rewrite <- H10 in Hlen. lia. }
  apply Zlength_nil_inv in Hl2. subst l2.
  rewrite app_nil_r in H9. rewrite H9 in *.
  sep_apply_l_atomic (seg_0_to_full data array_size_pre l1).
  sep_apply_l_atomic (proj1 (IntArray.undef_seg_empty data array_size_pre)).
  entailer!.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Admitted.

Lemma proof_of_p088_sort_array_entail_wit_5 : p088_sort_array_entail_wit_5.
Admitted.

Lemma proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Proof.
  pre_process.
  Exists (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l).
  Exists data_2.
  entailer!.
  try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (simpl; reflexivity).
  all: try reflexivity.
  all: try (rewrite Zlength_reverse_loop_helper; assumption).
  all: try assumption.
Qed.

Lemma proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Proof.
  pre_process. Exists sorted_l. Exists data_2.
  entailer!.
  try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (simpl; reflexivity).
  all: try reflexivity.
  all: try (match goal with
        H : (_ \/ _ <> 0) -> problem_88_spec input_l sorted_l
        |- problem_88_spec input_l sorted_l =>
        apply H; right;
        match goal with H0 : (_ % 2 <> 0) |- _ => exact H0 end
        end).
Qed.

Lemma proof_of_p088_sort_array_return_wit_3 : p088_sort_array_return_wit_3.
Proof.
  pre_process. Exists (nil : list Z). Exists retval_2.
  entailer!.
  try split_pures.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try (simpl; reflexivity).
  all: try reflexivity.
  all: try (match goal with
        H : array_size_pre = Zlength input_l |- problem_88_spec input_l nil =>
        apply Zlength_nil_inv in H; subst input_l;
        unfold problem_88_spec; split;
        [ apply Permutation_nil | simpl; reflexivity ]
        end).
Qed.
