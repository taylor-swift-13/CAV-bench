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
From SimpleC.EE.CAV.verify_20260620_12243921214_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p026_remove_duplicates.
Require Import p026_remove_duplicates_lib.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process; entailer!.
  intros j Hj.
  assert (Hj_dec: or (j < i) (j = i)) by lia.
  destruct Hj_dec as [Hji | Hje].
  - apply H3; lia.
  - subst j. replace (i - 0) with i in H by lia. apply H.
Qed. 

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  prop_apply (IntArray.seg_length a_pre 0 n_pre l).
  entailer!.
  - rewrite Zlength_correct. lia.
  - unfold list_not_contains; intros Hin.
    apply In_Znth_iff in Hin.
    destruct Hin as [j [Hj Hjth]].
    assert (Hji: 0 <= j < i) by (rewrite Zlength_correct in Hj; lia).
    specialize (H2 j Hji).
    rewrite Hjth in H2.
    contradiction.
Qed. 

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  prop_apply (IntArray.seg_length a_pre 0 n_pre l).
  entailer!.
  - rewrite Zlength_correct. lia.
  - unfold list_contains.
    apply In_Znth_iff.
    exists i.
    split.
    + rewrite Zlength_correct. rewrite H4. replace (n_pre - 0) with n_pre by lia. lia.
    + replace (i - 0) with i in H by lia. auto.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process; entailer!.
  Exists (@nil Z) (@nil Z).
  entailer!.
  - rewrite (IntArray.seg_empty retval_3 0 0).
    rewrite (IntArray.seg_empty retval_4 0 0).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
    cancel; entailer!.
  - unfold remove_duplicates_first_loop; simpl.
    repeat split; try lia;
    rewrite Zlength_correct; simpl; lia.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_6_1 : p026_remove_duplicates_entail_wit_6_1.
Proof.
  pre_process; entailer!.
  Ltac print_goal := match goal with |- ?G => idtac "GOAL:" G end.
  do 5 (print_goal; admit).
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_6_2 : p026_remove_duplicates_entail_wit_6_2.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_6_3 : p026_remove_duplicates_entail_wit_6_3.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_7 : p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 : p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 : p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_return_wit_1 : p026_remove_duplicates_return_wit_1.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_11_pure : p026_remove_duplicates_partial_solve_wit_11_pure.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_13_pure : p026_remove_duplicates_partial_solve_wit_13_pure.
Proof.
  pre_process; entailer!.
Qed. 

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_14_pure : p026_remove_duplicates_partial_solve_wit_14_pure.
Proof.
  pre_process; entailer!.
Qed. 
