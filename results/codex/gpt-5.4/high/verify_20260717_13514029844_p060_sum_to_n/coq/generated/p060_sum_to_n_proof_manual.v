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
From SimpleC.EE.CAV.verify_20260717_13514029844_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260717_13514029844_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p060_sum_to_n.
Local Open Scope sac.

Lemma proof_of_sum_to_n_return_wit_1_split_goal_1 : sum_to_n_return_wit_1_split_goal_1.
Proof.
  intros n_pre _ Hn_lo Hn_hi.
  unfold problem_60_spec_z, problem_60_spec.
  destruct (Z.Even_or_Odd n_pre) as [[k Hk] | [k Hk]].
  - rewrite Hk.
    assert (Hquot : ((2 * k) * (2 * k + 1)) ÷ 2 = k * (2 * k + 1)).
    {
      symmetry.
      apply Z.quot_unique_exact; [lia | nia].
    }
    rewrite Hquot.
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_mul.
    rewrite Nat2Z.inj_mul.
    rewrite Nat2Z.inj_add.
    repeat rewrite Z2Nat.id by nia.
    nia.
  - rewrite Hk.
    assert (Hquot : ((2 * k + 1) * (2 * k + 1 + 1)) ÷ 2 = (2 * k + 1) * (k + 1)).
    {
      symmetry.
      apply Z.quot_unique_exact; [lia | nia].
    }
    rewrite Hquot.
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_mul.
    rewrite Nat2Z.inj_mul.
    rewrite Nat2Z.inj_add.
    repeat rewrite Z2Nat.id by nia.
    nia.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_sum_to_n_return_wit_1_split_goal_1; assumption.
Qed.
