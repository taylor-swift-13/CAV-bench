Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260614_10415110239_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Require Import p058_common_lib.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  andp_cancel.
  all: try lia.
  intros k Hk. destruct (Z.eq_dec k i) as [Hk_i | Hk_i].
  - subst. replace (i - 0) with i in H by lia. auto.
  - apply H3. lia.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  andp_cancel.
  - unfold list_not_contains. intros HIn.
    apply In_Znth_iff in HIn as [j [Hj Hj_x]].
    apply H3 in Hj_x; lia.
  - auto.
  - cancel (IntArray.seg a_pre 0 n_pre l).
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  andp_cancel.
  - unfold list_contains. apply In_Znth_iff.
    exists i. split; auto.
  - auto.
  - cancel (IntArray.seg a_pre 0 n_pre l).
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - split_pures; dump_pre_spatial; auto.
    unfold common_first_loop. split; [lia |].
    unfold common_values. simpl. reflexivity.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l1_size_pre).
    sep_apply (IntArray.full_to_seg l2_pre l2_size_pre input_l2).
    change (sublist 0 0 input_l2) with (@nil Z).
    rewrite (IntArray.seg_empty retval_2 0 0).
    cancel (IntArray.undef_seg retval_2 0 l1_size_pre).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
Qed.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_l_2 (cons (Znth i input_l1 0) nil)).
  split_pure_spatial.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold common_first_loop in *.
    destruct H16 as [Hi_range Heq].
    split; [lia |].
    rewrite Heq.
    apply common_values_step_in; auto; try lia.
    + apply list_contains_In. auto.
    + intros HIn. apply list_not_contains_In in H5. contradiction.
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.undef_seg data (output_size + 1) l1_size_pre).
    cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons (Znth i input_l1 0) nil))).
Qed.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold common_first_loop in *.
    destruct H15 as [Hi_range Heq].
    split; [lia |].
    rewrite Heq.
    apply common_values_step_not_in; auto; try lia.
    left. apply list_not_contains_In. auto.
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
Qed.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold common_first_loop in *.
    destruct H13 as [Hi_range Heq].
    split; [lia |].
    rewrite Heq.
    apply common_values_step_not_in; auto; try lia.
    right.
    rewrite Heq in H4.
    apply list_contains_In in H4.
    apply common_values_In. auto.
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold common_first_loop in H14.
    destruct H14 as [Hi_range Heq].
    assert (Hi_eq : i = l1_size_pre) by lia.
    rewrite Hi_eq in Heq.
    assert (Hsub : sublist 0 l1_size_pre input_l1 = input_l1).
    { rewrite sublist_self; auto. }
    rewrite Hsub in Heq.
    apply problem_58_spec_perm with (output := output_l_2); auto.
    + rewrite Heq. reflexivity.
    + unfold sorted_int_list_by in H3. destruct (Z.eqb 1 0); auto.
  - cancel (IntArray.full data_2 l1_size_pre sorted_full_l).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
Qed.

Lemma proof_of_p058_common_partial_solve_wit_5_pure : p058_common_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p058_common_partial_solve_wit_7_pure : p058_common_partial_solve_wit_7_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; auto; try lia.
Qed.
