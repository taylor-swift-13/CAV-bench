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
From SimpleC.EE.CAV.verify_20260718_04132426214_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260718_04132426214_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260718_04132426214_p097_multiply.deps.p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hretval_nonneg : 0 <= retval).
    { rewrite PreH2. apply Z.abs_nonneg. }
    assert (Hretval2_nonneg : 0 <= retval_2).
    { rewrite PreH1. apply Z.abs_nonneg. }
    pose proof (Z.rem_bound_pos_pos retval 10 ltac:(lia) Hretval_nonneg) as Hretval_bounds.
    pose proof (Z.rem_bound_pos_pos retval_2 10 ltac:(lia) Hretval2_nonneg) as Hretval2_bounds.
    destruct Hretval_bounds as [Hretval_lo Hretval_hi].
    destruct Hretval2_bounds as [Hretval2_lo Hretval2_hi].
    assert (Hretval_le : retval % 10 <= 9) by lia.
    assert (Hretval2_le : retval_2 % 10 <= 9) by lia.
    eapply Z.le_trans with (m := 9 * 9).
    + apply Z.mul_le_mono_nonneg.
      * exact Hretval_lo.
      * exact Hretval_le.
      * exact Hretval2_lo.
      * exact Hretval2_le.
    + lia.
  - dump_pre_spatial.
    assert (Hretval_nonneg : 0 <= retval).
    { rewrite PreH2. apply Z.abs_nonneg. }
    assert (Hretval2_nonneg : 0 <= retval_2).
    { rewrite PreH1. apply Z.abs_nonneg. }
    pose proof (Z.rem_bound_pos_pos retval 10 ltac:(lia) Hretval_nonneg) as Hretval_bounds.
    pose proof (Z.rem_bound_pos_pos retval_2 10 ltac:(lia) Hretval2_nonneg) as Hretval2_bounds.
    destruct Hretval_bounds as [Hretval_lo Hretval_hi].
    destruct Hretval2_bounds as [Hretval2_lo Hretval2_hi].
    pose proof (Z.mul_nonneg_nonneg _ _ Hretval_lo Hretval2_lo) as Hprod_nonneg.
    lia.
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_97_spec.
    subst.
    rewrite (Z.rem_mod_nonneg (Zabs a_pre) 10).
    2: apply Z.abs_nonneg.
    2: lia.
    rewrite (Z.rem_mod_nonneg (Zabs b_pre) 10).
    2: apply Z.abs_nonneg.
    2: lia.
    reflexivity.
Qed.
