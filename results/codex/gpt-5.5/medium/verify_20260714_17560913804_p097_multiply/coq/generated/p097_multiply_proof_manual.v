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
From SimpleC.EE.CAV.verify_20260714_17560913804_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260714_17560913804_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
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
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    rewrite !Z.rem_mod_nonneg by (try apply Zabs_pos; lia).
    pose proof (Z.mod_pos_bound (Zabs a_pre) 10 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Zabs b_pre) 10 ltac:(lia)).
    destruct H as [? ?].
    destruct H0 as [? ?].
    assert (Hprod : Zabs a_pre mod 10 * (Zabs b_pre mod 10) <= 9 * 9).
    {
      apply Z.mul_le_mono_nonneg; lia.
    }
    eapply Z.le_trans.
    + exact Hprod.
    + vm_compute. discriminate.
  - dump_pre_spatial.
    subst.
    rewrite !Z.rem_mod_nonneg by (try apply Zabs_pos; lia).
    pose proof (Z.mod_pos_bound (Zabs a_pre) 10 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Zabs b_pre) 10 ltac:(lia)).
    destruct H as [? ?].
    destruct H0 as [? ?].
    eapply Z.le_trans with (m := 0).
    + vm_compute. discriminate.
    + apply Z.mul_nonneg_nonneg; assumption.
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_97_spec.
    subst.
    rewrite !Z.rem_mod_nonneg by (try apply Zabs_pos; lia).
    reflexivity.
Qed.
