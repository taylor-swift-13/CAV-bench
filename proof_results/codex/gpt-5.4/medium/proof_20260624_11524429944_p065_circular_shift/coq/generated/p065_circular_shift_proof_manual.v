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
From SimpleC.EE.CAV.proof_20260624_11524429944_p065_circular_shift Require Import p065_circular_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import base_conversion_lib.
Require Import p065_circular_shift.
Local Open Scope sac.

Lemma proof_of_p065_circular_shift_safety_wit_23 : p065_circular_shift_safety_wit_23.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hrem : 0 <= Z.rem tmp 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [_ Hlt].
    eapply Z.le_trans with (m := 57).
    + apply (proj1 (Z.add_le_mono_l (Z.rem tmp 10) 9 48)).
      apply (proj1 (Z.lt_le_pred (Z.rem tmp 10) 10)).
      exact Hlt.
    + change (57 <= 2147483647). lia.
  - dump_pre_spatial.
    assert (Hrem : 0 <= Z.rem tmp 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [Hnonneg _].
    eapply Z.le_trans with (m := 0).
    + change (-2147483648 <= 0). lia.
    + apply Z.add_nonneg_nonneg; lia.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_1 : p065_circular_shift_entail_wit_1.
Proof.
  pre_process.
  subst x_pre.
  simpl.
  split_pure_spatial.
  - cbn.
    sep_apply_l_atomic (CharArray.seg_single retval 0 48).
    sep_apply_l_atomic (CharArray.seg_to_full retval 0 1 (48 :: nil)).
    sep_apply_l_atomic (CharArray.seg_single retval 1 0).
    sep_apply_l_atomic (CharArray.seg_to_full retval 1 2 (0 :: nil)).
    sep_apply_l_atomic (CharArray.full_merge_to_full retval 0 1 (48 :: nil) (0 :: nil)).
    + split.
      * lia.
      * lia.
    + cbn.
      cancel.
      unfold derivable1, andp, emp.
      simpl.
      intros.
      tauto.
  - dump_pre_spatial.
    simpl.
    repeat split; try lia; try reflexivity; auto.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_2 : p065_circular_shift_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_3 : p065_circular_shift_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_4 : p065_circular_shift_entail_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_5 : p065_circular_shift_entail_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_6 : p065_circular_shift_entail_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_7 : p065_circular_shift_entail_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_8 : p065_circular_shift_entail_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_9 : p065_circular_shift_entail_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_10 : p065_circular_shift_entail_wit_10.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_11 : p065_circular_shift_entail_wit_11.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_12_2 : p065_circular_shift_entail_wit_12_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_13 : p065_circular_shift_entail_wit_13.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_14 : p065_circular_shift_entail_wit_14.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_15 : p065_circular_shift_entail_wit_15.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_16_1 : p065_circular_shift_entail_wit_16_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_16_2 : p065_circular_shift_entail_wit_16_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_17 : p065_circular_shift_entail_wit_17.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_18_1 : p065_circular_shift_entail_wit_18_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_18_2 : p065_circular_shift_entail_wit_18_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_return_wit_1 : p065_circular_shift_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p065_circular_shift_partial_solve_wit_6_pure : p065_circular_shift_partial_solve_wit_6_pure.
Proof.
  pre_process.
  dump_pre_spatial; lia.
Qed.
