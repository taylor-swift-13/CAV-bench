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
From SimpleC.EE.CAV.verify_20260701_01405432036_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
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
  entailer!.
  sep_apply (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  cancel (IntArray.undef_seg retval_3 0 lst_size_pre).
  assert (Heq : sublist 0 0 input_l = nil) by reflexivity.
  rewrite Heq.
  unfold IntArray.seg.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  assert (Hlen : 0 <= i < Zlength input_l) by (split; [apply H3| rewrite <- H7; exact H]).
  pose proof (sublist_single 0 i input_l Hlen) as Hsingle.
  pose proof (sublist_split 0 (i+1) i input_l ltac:(lia) ltac:(lia)) as Hsplit.
  rewrite Hsingle in Hsplit.
  rewrite <- Hsplit.
  cancel (IntArray.seg sorted 0 (i + 1) (sublist 0 (i + 1) input_l)).
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  assert (Heq : i = lst_size_pre) by lia.
  subst i.
  entailer!.
  Unshelve.
  all: try (apply Zlength_sublist0; lia).
  all: try entailer!.
Admitted.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  Exists data out (strange_output_prefix lst_size_pre 0 sorted_l_2) sorted_full_l_2 sorted_l_2.
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5_1 : p070_strange_sort_list_entail_wit_5_1.
Proof.
  pre_process.
  entailer!.
  Exists (app prefix_l_2 (cons (Znth (i ÷ 2) sorted_full_l_2 0) nil)) sorted_full_l_2 sorted_l_2.
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5_2 : p070_strange_sort_list_entail_wit_5_2.
Proof.
  pre_process.
  entailer!.
  Exists (app prefix_l_2 (cons (Znth (lst_size_pre - 1 - (i ÷ 2)) sorted_full_l_2 0) nil)) sorted_full_l_2 sorted_l_2.
  entailer!.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  entailer!.
  Exists data_2 (strange_output lst_size_pre sorted_l).
  entailer!.
Qed.
