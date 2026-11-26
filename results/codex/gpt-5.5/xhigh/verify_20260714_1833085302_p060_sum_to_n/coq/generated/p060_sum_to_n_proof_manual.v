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
From SimpleC.EE.CAV.verify_20260714_1833085302_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260714_1833085302_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p060_sum_to_n.
Local Open Scope sac.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_60_spec_z, problem_60_spec.
  assert (Heven : Z.Even (n_pre * (n_pre + 1))).
  {
    apply Z.even_spec.
    rewrite Z.even_mul, Z.even_add.
    simpl.
    destruct (Z.even n_pre); reflexivity.
  }
  destruct Heven as [k Hk].
  assert (Hq : n_pre * (n_pre + 1) ÷ 2 = k).
  {
    rewrite Hk.
    replace (2 * k) with (k * 2) by lia.
    rewrite Z.quot_mul by lia.
    reflexivity.
  }
  assert (Hk_nonneg : 0 <= k) by nia.
  rewrite Hq.
  apply Nat2Z.inj.
  repeat rewrite Nat2Z.inj_mul.
  repeat rewrite Nat2Z.inj_add.
  repeat rewrite Z2Nat.id by lia.
  lia.
Qed.
