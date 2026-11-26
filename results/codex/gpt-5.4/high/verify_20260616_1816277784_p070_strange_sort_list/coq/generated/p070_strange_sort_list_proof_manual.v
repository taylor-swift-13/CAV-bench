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
From SimpleC.EE.CAV.verify_20260616_1816277784_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p070_strange_sort_list.
Local Open Scope sac.

Lemma proof_of_p070_strange_sort_list_entail_wit_1 : p070_strange_sort_list_entail_wit_1.
Proof.
  pre_process.
  rewrite (IntArray.seg_empty retval_3 0 0) by reflexivity.
  rewrite strange_output_prefix_zero.
  sep_apply IntArray.undef_full_to_undef_seg.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  assert (Hlen : Zlength input_l = lst_size_pre) by lia.
  split_pure_spatial.
  - rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    simpl.
    cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - rewrite <- H5.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by lia.
    cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5 : p070_strange_sort_list_entail_wit_5.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  rewrite (IntArray.seg_empty data 0 0) by reflexivity.
  rewrite strange_output_prefix_zero.
  sep_apply IntArray.undef_full_to_undef_seg.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6 : p070_strange_sort_list_entail_wit_6.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_7 : p070_strange_sort_list_entail_wit_7.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_8_1 : p070_strange_sort_list_entail_wit_8_1.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  rewrite strange_output_prefix_even_step by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_8_2 : p070_strange_sort_list_entail_wit_8_2.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  rewrite strange_output_prefix_odd_step by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_9 : p070_strange_sort_list_entail_wit_9.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  Exists sorted_full_l_2 sorted_l_2.
  rewrite strange_output_prefix_done by lia.
  rewrite (IntArray.undef_seg_empty data lst_size_pre).
  sep_apply_l_atomic (IntArray.seg_to_full data 0 lst_size_pre (strange_output lst_size_pre sorted_l_2)).
  split_pure_spatial.
  - cancel.
  - split_pures; try easy; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength data_2 lst_size_pre (strange_output lst_size_pre sorted_l)).
  Intros_p Hlen.
  Exists (strange_output lst_size_pre sorted_l) data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try easy.
Qed.
