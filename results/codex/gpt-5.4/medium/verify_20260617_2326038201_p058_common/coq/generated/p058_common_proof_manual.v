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
From SimpleC.EE.CAV.verify_20260617_2326038201_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p058_common.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  change (sublist 0 0 l) with (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_not_contains.
    simpl.
    tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    replace (i - 0) with i in H by lia.
    unfold list_not_contains in *.
    intro Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + apply H6; exact Hin.
    + simpl in Hin.
      destruct Hin as [Hin | Hin].
      * apply H. exact Hin.
      * contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    assert (Hi : i = n_pre) by lia.
    subst i.
    rewrite H2 in H5.
    rewrite (sublist_self l (Zlength l)) in H5 by reflexivity.
    exact H5.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_contains.
    replace (i - 0) with i in H by lia.
    rewrite <- (sublist_self l (Zlength l)) by reflexivity.
    rewrite (sublist_split 0 (Zlength l) (i + 1) l) by lia.
    apply in_or_app.
    left.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    apply in_or_app.
    right.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    left.
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  Exists input_l1.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l1_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  change (sublist 0 0 input_l1) with (@nil Z).
  entailer!.
  unfold common_first_loop, common_values, common_values_aux.
  simpl.
  split.
  - lia.
  - reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_3 : p058_common_entail_wit_3.
Proof.
  pre_process.
  Exists data_l_2.
  Exists output_l_2.
  entailer!.
Qed.

Lemma proof_of_p058_common_entail_wit_4 : p058_common_entail_wit_4.
Proof.
  pre_process.
  Exists data_l_2.
  Exists output_l_2.
  entailer!.
Qed.

Lemma proof_of_p058_common_partial_solve_wit_5_pure : p058_common_partial_solve_wit_5_pure.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p058_common_partial_solve_wit_7_pure : p058_common_partial_solve_wit_7_pure.
Proof.
  pre_process.
  entailer!.
Qed.
