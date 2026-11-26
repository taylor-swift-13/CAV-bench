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
From SimpleC.EE.CAV.verify_20260620_08261720208_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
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
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg retval_3 0 lst_size_pre).
  - dump_pre_spatial. lia.
  - unfold IntArray.undef_seg at 1; simpl.
    unfold IntArray.seg at 1; simpl.
    split_pure_spatial.
    + Intros_p Heq.
      cancel (IntArray.undef_seg retval_3 0 lst_size_pre).
      cancel (IntArray.undef_full retval_2 lst_size_pre).
      cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
      cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
      cancel (IntArray.full lst_pre lst_size_pre input_l).
    + Intros_p Heq.
      split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  replace (sublist 0 (i + 1) input_l)
    with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel (IntArray.seg sorted 0 (i + 1) (sublist 0 i input_l ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg sorted (i + 1) lst_size_pre).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  assert (i = lst_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (((&( "i" )) # Int |-> lst_size_pre)).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel (IntArray.seg sorted 0 lst_size_pre (sublist 0 lst_size_pre input_l)).
    cancel (IntArray.undef_seg sorted lst_size_pre lst_size_pre).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg data 0 lst_size_pre).
  - dump_pre_spatial. lia.
  - unfold IntArray.undef_seg at 1; simpl.
    unfold IntArray.seg at 1; unfold strange_output_prefix; simpl.
    split_pure_spatial.
    + Intros_p Heq.
      cancel (IntArray.full lst_pre lst_size_pre input_l).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
      cancel (IntArray.undef_seg data 0 lst_size_pre).
      cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
    + Intros_p Heq.
      split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5 : p070_strange_sort_list_entail_wit_5.
Proof.
  pre_process.
  assert (Hq0: 0 <= i ÷ 2) by (apply Z.quot_pos; lia).
  assert (Hqle: i ÷ 2 <= i) by (apply Z.quot_le_upper_bound; lia).
  assert (Hqrange: 0 <= i ÷ 2 < lst_size_pre) by lia.
  assert (Hhirange: 0 <= lst_size_pre - 1 - i ÷ 2 < lst_size_pre) by lia.
  Exists sorted_full_l_2 sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.seg data 0 i (strange_output_prefix lst_size_pre i sorted_l_2)).
    cancel (IntArray.undef_seg data i lst_size_pre).
    cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_1 : p070_strange_sort_list_entail_wit_6_1.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  assert (Hsnoc:
    strange_output_prefix lst_size_pre (i + 1) sorted_l_2 =
      strange_output_prefix lst_size_pre i sorted_l_2 ++
      Znth (i ÷ 2) sorted_full_l_2 0 :: nil).
  {
    rewrite <- H14.
    unfold strange_output_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id; lia).
    f_equal.
    unfold strange_index.
    rewrite H.
    simpl.
    f_equal.
    rewrite (Znth_sublist0 0 (i ÷ 2) lst_size_pre sorted_full_l_2) by lia.
    reflexivity.
  }
  rewrite Hsnoc.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.seg data 0 (i + 1)
      (strange_output_prefix lst_size_pre i sorted_l_2 ++ Znth (i ÷ 2) sorted_full_l_2 0 :: nil)).
    cancel (IntArray.undef_seg data (i + 1) lst_size_pre).
    cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_2 : p070_strange_sort_list_entail_wit_6_2.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  assert (Hsnoc:
    strange_output_prefix lst_size_pre (i + 1) sorted_l_2 =
      strange_output_prefix lst_size_pre i sorted_l_2 ++
      Znth (lst_size_pre - 1 - i ÷ 2) sorted_full_l_2 0 :: nil).
  {
    rewrite <- H14.
    unfold strange_output_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id; lia).
    f_equal.
    unfold strange_index.
    destruct (Z.rem i 2 =? 0) eqn:Heq.
    - apply Z.eqb_eq in Heq. contradiction.
    - simpl.
      f_equal.
      rewrite (Znth_sublist0 0 (lst_size_pre - 1 - i ÷ 2) lst_size_pre sorted_full_l_2) by lia.
      reflexivity.
  }
  rewrite Hsnoc.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.seg data 0 (i + 1)
      (strange_output_prefix lst_size_pre i sorted_l_2 ++
       Znth (lst_size_pre - 1 - i ÷ 2) sorted_full_l_2 0 :: nil)).
    cancel (IntArray.undef_seg data (i + 1) lst_size_pre).
    cancel (IntArray.full sorted lst_size_pre sorted_full_l_2).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_7 : p070_strange_sort_list_entail_wit_7.
Proof.
  pre_process.
  assert (i = lst_size_pre) by lia.
  subst i.
  Exists sorted_l_2.
  unfold strange_output.
  sep_apply_l_atomic (IntArray.seg_to_full data 0 lst_size_pre
    (strange_output_prefix lst_size_pre lst_size_pre sorted_l_2)).
  replace (data + 0 * sizeof(INT)) with data by lia.
  replace (lst_size_pre - 0) with lst_size_pre by lia.
  split_pure_spatial.
  - cancel (((&( "i" )) # Int |-> lst_size_pre)).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full data lst_size_pre (strange_output_prefix lst_size_pre lst_size_pre sorted_l_2)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  Exists (strange_output lst_size_pre sorted_l) data_2.
  assert (Hzlen: Zlength (strange_output lst_size_pre sorted_l) = lst_size_pre).
  {
    unfold strange_output, strange_output_prefix.
    assert (Hnat: forall n,
      Zlength (strange_output_prefix_nat lst_size_pre n sorted_l) = Z.of_nat n).
    {
      induction n as [|n IH].
      - reflexivity.
      - simpl.
        rewrite Zlength_app, IH.
        rewrite Zlength_cons, Zlength_nil.
        lia.
    }
    rewrite Hnat.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full data_2 lst_size_pre (strange_output lst_size_pre sorted_l)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p070_strange_sort_list_partial_solve_wit_6_pure : p070_strange_sort_list_partial_solve_wit_6_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; try lia; auto.
  apply sublist_self.
  exact H4.
Qed.
