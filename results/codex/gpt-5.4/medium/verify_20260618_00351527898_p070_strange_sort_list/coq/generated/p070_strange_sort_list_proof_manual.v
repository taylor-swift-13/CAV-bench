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
From SimpleC.EE.CAV.verify_20260618_00351527898_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p070_strange_sort_list.
Local Open Scope sac.

Lemma strange_output_prefix_step_local :
  forall size k sorted_l,
    0 <= k ->
    strange_output_prefix size (k + 1) sorted_l =
    strange_output_prefix size k sorted_l ++ cons (Znth (strange_index size k) sorted_l 0) nil.
Proof.
  intros size k sorted_l Hk.
  unfold strange_output_prefix.
  rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r.
  simpl.
  replace (Z.of_nat (Z.to_nat k)) with k by (rewrite Z2Nat.id by lia; reflexivity).
  reflexivity.
Qed.

Lemma strange_index_even_local :
  forall size k,
    0 <= k ->
    k mod 2 = 0 ->
    strange_index size k = k ÷ 2.
Proof.
  intros size k Hnonneg Hk.
  unfold strange_index.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Hk.
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

Lemma strange_index_odd_local :
  forall size k,
    0 <= k ->
    k mod 2 <> 0 ->
    strange_index size k = size - 1 - (k ÷ 2).
Proof.
  intros size k Hnonneg Hk.
  unfold strange_index.
  rewrite Z.rem_mod_nonneg by lia.
  destruct (Z.eqb_spec (k mod 2) 0); lia || reflexivity.
Qed.

Lemma sublist_snoc_local {A : Type} :
  forall (d : A) i (l : list A),
    0 <= i < Zlength l ->
    sublist 0 (i + 1) l = sublist 0 i l ++ cons (Znth i l d) nil.
Proof.
  intros d i l Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single d i l) by lia.
  reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_1 : p070_strange_sort_list_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_3 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_3 0 lst_size_pre).
    cancel (IntArray.undef_full retval_2 lst_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity; try exact H; try exact H0; try exact H1.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  Exists (sublist 0 (i + 1) input_l).
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi_range0 : 0 <= i < lst_size_pre) by lia.
  assert (Hi_range : 0 <= i < Zlength input_l).
  { rewrite Hlen. exact Hi_range0. }
  split_pure_spatial.
  - rewrite (sublist_snoc_local 0 i input_l) by exact Hi_range.
    cancel (IntArray.seg sorted 0 (i + 1) (sublist 0 i input_l ++ cons (Znth i input_l 0) nil)).
    cancel (IntArray.undef_seg sorted (i + 1) lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.undef_full data lst_size_pre).
  - repeat split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite (sublist_snoc_local 0 i input_l) by exact Hi_range.
      reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_app.
      simpl.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  Exists copied_l_2.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel (IntArray.seg sorted 0 lst_size_pre copied_l_2).
    cancel (IntArray.undef_seg sorted lst_size_pre lst_size_pre).
  - repeat split_pures; dump_pre_spatial; try exact H0; try exact H1; try exact H2; try lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hcopied : copied_l = input_l).
  {
    subst copied_l.
    rewrite sublist_same by lia.
    reflexivity.
  }
  subst copied_l.
  assert (Hfull : sorted_full_l = sorted_l_2).
  {
    rewrite <- H1.
    rewrite sublist_same by lia.
    reflexivity.
  }
  subst sorted_full_l.
  split_pure_spatial.
  - cancel (IntArray.full sorted lst_size_pre sorted_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.undef_full data lst_size_pre).
  - repeat split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      rewrite Hcopied in H3.
      exact H3.
    + dump_pre_spatial.
      rewrite Hcopied in H4.
      exact H4.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5 : p070_strange_sort_list_entail_wit_5.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists sorted_l_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data lst_size_pre).
  change (strange_output_prefix lst_size_pre 0 sorted_l_2) with (@nil Z).
  rewrite (IntArray.seg_empty data 0 0).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full sorted lst_size_pre sorted_l_2).
    cancel (IntArray.seg data 0 0 nil).
    cancel (IntArray.undef_seg data 0 lst_size_pre).
  - repeat split_pures; dump_pre_spatial; try exact H; try exact H0; try exact H1; try lia; try reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6 : p070_strange_sort_list_entail_wit_6.
Proof.
  pre_process.
  Exists output_l_2.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full sorted lst_size_pre sorted_l_2).
    cancel (IntArray.seg data 0 k output_l_2).
    cancel (IntArray.undef_seg data k lst_size_pre).
  - repeat split_pures; dump_pre_spatial; try exact H; try exact H0; try exact H1; try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7; try lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_7 : p070_strange_sort_list_entail_wit_7.
Proof.
  pre_process.
  Exists output_l_2.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full sorted lst_size_pre sorted_l_2).
    cancel (IntArray.seg data 0 k output_l_2).
    cancel (IntArray.undef_seg data k lst_size_pre).
  - repeat split_pures; dump_pre_spatial; try exact H; try exact H0; try exact H1; try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7; try lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_8_1 : p070_strange_sort_list_entail_wit_8_1.
Proof.
  pre_process.
  Exists (strange_output_prefix lst_size_pre (k + 1) sorted_l_2).
  Exists sorted_l_2.
  rewrite strange_output_prefix_step_local by lia.
  rewrite strange_index_even_local by exact H7.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (k + 1) (strange_output_prefix lst_size_pre k sorted_l_2 ++ cons (Znth (k ÷ 2) sorted_l_2 0) nil)).
    cancel (IntArray.undef_seg data (k + 1) lst_size_pre).
    cancel (IntArray.full sorted lst_size_pre sorted_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite strange_output_prefix_step_local by lia.
      rewrite strange_index_even_local by exact H7.
      exact H6.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_8_2 : p070_strange_sort_list_entail_wit_8_2.
Proof.
  pre_process.
  Exists (strange_output_prefix lst_size_pre (k + 1) sorted_l_2).
  Exists sorted_l_2.
  rewrite strange_output_prefix_step_local by lia.
  rewrite strange_index_odd_local by exact H7.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (k + 1) (strange_output_prefix lst_size_pre k sorted_l_2 ++ cons (Znth ((lst_size_pre - 1) - (k ÷ 2)) sorted_l_2 0) nil)).
    cancel (IntArray.undef_seg data (k + 1) lst_size_pre).
    cancel (IntArray.full sorted lst_size_pre sorted_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite strange_output_prefix_step_local by lia.
      rewrite strange_index_odd_local by exact H7.
      exact H6.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2.
  Exists data_2.
  assert (Hk : k = lst_size_pre) by lia.
  subst k.
  rewrite <- H9 in H7.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full data_2 0 lst_size_pre output_l_2).
    replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
    cancel (IntArray.full data_2 lst_size_pre output_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H9 in H6.
      exact H6.
Qed.
