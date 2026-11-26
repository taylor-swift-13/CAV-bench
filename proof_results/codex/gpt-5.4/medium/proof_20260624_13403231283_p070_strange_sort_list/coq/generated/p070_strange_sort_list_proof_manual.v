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
From SimpleC.EE.CAV.proof_20260624_13403231283_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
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
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  change (copy_prefix 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_3 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_3 0 lst_size_pre).
    cancel (IntArray.undef_full retval_2 lst_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  assert (Hprefix :
    copy_prefix (i + 1) input_l =
    copy_prefix i input_l ++ Znth i input_l 0 :: nil).
  {
    unfold copy_prefix.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  rewrite Hprefix.
  split_pure_spatial.
  - cancel (IntArray.seg sorted 0 (i + 1) (copy_prefix i input_l ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg sorted (i + 1) lst_size_pre).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.undef_full data lst_size_pre).
  - repeat split_pures;
      try solve [dump_pre_spatial; auto; try lia];
      try solve [dump_pre_spatial; intros; lia].
    dump_pre_spatial.
    rewrite Zlength_app, <- H9. simpl. reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  rewrite H9.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (((&("i"))) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel (IntArray.seg sorted 0 lst_size_pre input_l).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  assert (Hsorted : sorted_full_l_2 = sorted_l_2).
  { rewrite (sublist_self sorted_full_l_2 lst_size_pre) in H1 by lia. exact H1. }
  subst sorted_l_2.
  Exists sorted_full_l_2, sorted_full_l_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data lst_size_pre).
  change (strange_output_prefix lst_size_pre 0 sorted_full_l_2) with (@nil Z).
  rewrite (IntArray.seg_empty data 0 0).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
    cancel (IntArray.undef_seg data 0 lst_size_pre).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5_1 : p070_strange_sort_list_entail_wit_5_1.
Proof.
  pre_process.
  assert (Hsorted : sorted_full_l_2 = sorted_l_2).
  { rewrite (sublist_self sorted_full_l_2 lst_size_pre) in H8 by lia. exact H8. }
  subst sorted_l_2.
  Exists sorted_full_l_2, sorted_full_l_2.
  assert (Hprefix :
    strange_output_prefix (lst_size_pre) (i + 1) sorted_full_l_2 =
    strange_output_prefix (lst_size_pre) i sorted_full_l_2 ++
    Znth (i ÷ 2) sorted_full_l_2 0 :: nil).
  {
    unfold strange_output_prefix.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Hrem : Z.rem i 2 = 0) by lia.
    unfold strange_index.
    rewrite Hrem.
    reflexivity.
  }
  rewrite Hprefix.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
    cancel (IntArray.seg data 0 (i + 1)
      (strange_output_prefix lst_size_pre i sorted_full_l_2 ++
       Znth (i ÷ 2) sorted_full_l_2 0 :: nil)).
    cancel (IntArray.undef_seg data (i + 1) lst_size_pre).
  - repeat split_pures;
      try solve [dump_pre_spatial; auto; try lia];
      try solve [dump_pre_spatial; intros; lia].
    dump_pre_spatial.
    rewrite Zlength_app, <- H14. simpl. reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5_2 : p070_strange_sort_list_entail_wit_5_2.
Proof.
  pre_process.
  assert (Hsorted : sorted_full_l_2 = sorted_l_2).
  { rewrite (sublist_self sorted_full_l_2 lst_size_pre) in H8 by lia. exact H8. }
  subst sorted_l_2.
  Exists sorted_full_l_2, sorted_full_l_2.
  assert (Hprefix :
    strange_output_prefix (lst_size_pre) (i + 1) sorted_full_l_2 =
    strange_output_prefix (lst_size_pre) i sorted_full_l_2 ++
    Znth (lst_size_pre - 1 - (i ÷ 2)) sorted_full_l_2 0 :: nil).
  {
    unfold strange_output_prefix.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Hrem : Z.rem i 2 <> 0) by lia.
    unfold strange_index.
    destruct (Z.eqb_spec (Z.rem i 2) 0); [contradiction|].
    reflexivity.
  }
  rewrite Hprefix.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
    cancel (IntArray.seg data 0 (i + 1)
      (strange_output_prefix lst_size_pre i sorted_full_l_2 ++
       Znth (lst_size_pre - 1 - (i ÷ 2)) sorted_full_l_2 0 :: nil)).
    cancel (IntArray.undef_seg data (i + 1) lst_size_pre).
  - repeat split_pures;
      try solve [dump_pre_spatial; auto; try lia];
      try solve [dump_pre_spatial; intros; lia].
    dump_pre_spatial.
    rewrite Zlength_app, <- H14. simpl. reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  Exists (strange_output lst_size_pre sorted_l), data_2.
  unfold strange_output.
  rewrite IntArray.seg_to_full.
  2: lia.
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full data_2 lst_size_pre (strange_output_prefix lst_size_pre lst_size_pre sorted_l)).
  - split_pures; dump_pre_spatial; lia.
Qed.
