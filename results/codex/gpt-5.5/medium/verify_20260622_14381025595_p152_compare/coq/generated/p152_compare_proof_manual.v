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
From SimpleC.EE.CAV.verify_20260622_14381025595_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  assert (0 <= i < Zlength game_l) by lia.
  specialize (H11 i H16).
  entailer!.
Qed. 

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 guess_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
  unfold compare_prefix, compare_prefix_list, compare_list.
  simpl.
  repeat split; try lia.
Qed. 

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  assert (compare_list_app_local: forall l1 l1' l2 l2',
    Zlength l1 = Zlength l2 ->
    compare_list (l1 ++ l1') (l2 ++ l2') =
    compare_list l1 l2 ++ compare_list l1' l2').
  {
    induction l1 as [|a l1 IH]; intros l1' l2 l2' Hlen;
      destruct l2 as [|b l2]; simpl in *.
    - reflexivity.
    - pose proof (Zlength_nonneg l2).
      rewrite (@Zlength_nil Z) in Hlen.
      rewrite (@Zlength_cons Z b l2) in Hlen.
      lia.
    - pose proof (Zlength_nonneg l1).
      rewrite (@Zlength_nil Z) in Hlen.
      rewrite (@Zlength_cons Z a l1) in Hlen.
      lia.
    - f_equal. apply IH. rewrite !Zlength_cons in Hlen. lia.
  }
  assert (compare_prefix_snoc_local: forall i game guess output retval,
    0 <= i < Zlength game ->
    i < Zlength guess ->
    compare_prefix i game guess output ->
    retval = Z.abs (Znth i game 0 - Znth i guess 0) ->
    compare_prefix (i + 1) game guess (output ++ retval :: nil)).
  {
    intros j game guess output retval Hgame Hguess Hprefix Hretval.
    unfold compare_prefix in *.
    destruct Hprefix as [[Hlo Hgame_len] [Hguess_len Hout]].
    repeat split; try lia.
    unfold compare_prefix_list in *.
    rewrite Hout, Hretval.
    rewrite (sublist_split 0 (j + 1) j game) by lia.
    rewrite (sublist_split 0 (j + 1) j guess) by lia.
    rewrite (sublist_single 0 j game) by lia.
    rewrite (sublist_single 0 j guess) by lia.
    rewrite compare_list_app_local.
    - reflexivity.
    - rewrite !Zlength_sublist0; lia.
  }
  pre_process.
  Exists (output_l_2 ++ retval :: nil).
  entailer!.
  - apply compare_prefix_snoc_local; try lia; auto.
  - rewrite Zlength_app_cons. lia.
Qed. 

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  assert (compare_list_Zlength_local: forall l1 l2,
    Zlength l1 = Zlength l2 ->
    Zlength (compare_list l1 l2) = Zlength l1).
  {
    induction l1 as [|a l1 IH]; intros l2 Hlen;
      destruct l2 as [|b l2]; simpl in *.
    - reflexivity.
    - pose proof (Zlength_nonneg l2).
      rewrite (@Zlength_nil Z) in Hlen.
      rewrite (@Zlength_cons Z b l2) in Hlen.
      lia.
    - pose proof (Zlength_nonneg l1).
      rewrite (@Zlength_nil Z) in Hlen.
      rewrite (@Zlength_cons Z a l1) in Hlen.
      lia.
    - rewrite !Zlength_cons in *. rewrite IH; lia.
  }
  assert (compare_list_Znth_local: forall l1 l2 i,
    Zlength l1 = Zlength l2 ->
    0 <= i < Zlength l1 ->
    Znth i (compare_list l1 l2) 0 =
    Z.abs (Znth i l1 0 - Znth i l2 0)).
  {
    induction l1 as [|a l1 IH]; intros l2 j Hlen Hj;
      destruct l2 as [|b l2]; simpl in *.
    - rewrite (@Zlength_nil Z) in Hj. lia.
    - rewrite (@Zlength_nil Z) in Hlen.
      rewrite (@Zlength_cons Z b l2) in Hlen.
      pose proof (Zlength_nonneg l2). lia.
    - rewrite (@Zlength_nil Z) in Hlen.
      rewrite (@Zlength_cons Z a l1) in Hlen.
      pose proof (Zlength_nonneg l1). lia.
    - destruct (Z.eq_dec j 0) as [->|Hnz].
      + reflexivity.
      + rewrite !Znth_cons by lia.
        apply IH.
        * rewrite (@Zlength_cons Z a l1) in Hlen.
          rewrite (@Zlength_cons Z b l2) in Hlen.
          lia.
        * rewrite (@Zlength_cons Z a l1) in Hj.
          pose proof (Zlength_nonneg l1).
          lia.
  }
  assert (compare_prefix_full_spec_local: forall game guess output i,
    i = Zlength game ->
    Zlength game = Zlength guess ->
    Zlength output = i ->
    compare_prefix i game guess output ->
    problem_152_spec game guess output).
  {
    intros game guess output j Hj Hlen Houtlen Hprefix.
    unfold problem_152_spec.
    unfold compare_prefix in Hprefix.
    destruct Hprefix as [_ [_ Hout]].
    subst j.
    unfold compare_prefix_list in Hout.
    rewrite !sublist_self in Hout by lia.
    subst output.
    repeat split.
    - lia.
    - rewrite compare_list_Zlength_local; lia.
    - intros k Hk. apply compare_list_Znth_local; lia.
  }
  pre_process.
  Exists output_l_2 n data_2.
  assert (i = n) by lia.
  subst i.
  rewrite H16.
  rewrite (IntArray.undef_seg_empty data_2 n).
  sep_apply_l_atomic (IntArray.seg_to_full data_2 0 n output_l_2).
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply compare_prefix_full_spec_local with (i := Zlength output_l_2); auto; lia.
Qed. 

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  pre_process.
  assert (0 <= i < Zlength game_l) by lia.
  specialize (H11 i H16).
  entailer!.
Qed. 
