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
From SimpleC.EE.CAV.verify_20260616_01403425481_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260616_01403425481_p088_sort_array.deps.p088_sort_array.
Local Open Scope sac.

Lemma proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - unfold sort_array_input_range in H8.
    destruct H8 as [_ Hsum].
    dump_pre_spatial.
    replace (array_size_pre - 1) with (Zlength input_l - 1) by lia.
    apply Hsum.
    lia.
  - unfold sort_array_input_range in H8.
    destruct H8 as [Hrange _].
    dump_pre_spatial.
    assert (H0i : 0 <= Znth 0 input_l 0 <= INT_MAX) by (apply Hrange; lia).
    assert (Hlasti : 0 <= Znth (array_size_pre - 1) input_l 0 <= INT_MAX).
    { replace (array_size_pre - 1) with (Zlength input_l - 1) by lia.
      apply Hrange; lia. }
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 array_size_pre).
  Exists nil.
  Exists input_l.
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    + reflexivity.
    + rewrite Zlength_nil. reflexivity.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    + unfold reverse_loop, reverse_loop_nat.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Proof.
  pre_process.
  Exists (reverse_loop array_size_pre k sorted_l).
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    + exact H.
    + assert (Hk : k = array_size_pre / 2) by lia.
      subst k.
      apply H3.
      split; lia.
Qed.

Lemma proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    + apply H3.
      right.
      exact H.
Qed.
