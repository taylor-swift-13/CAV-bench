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
From SimpleC.EE.CAV.verify_20260722_10312023840_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260722_10312023840_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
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
  intros n_pre PreH1 PreH2 PreH3.
  unfold problem_60_spec_z, problem_60_spec.
  assert (Hnpos : 0 <= n_pre) by lia.
  assert (Hppos : 0 <= n_pre * (n_pre + 1)) by nia.
  assert (Hkpos : 0 <= n_pre * (n_pre + 1) ÷ 2) by (apply Z.quot_pos; [ nia | lia ]).
  assert (Hdiv : 2 * (n_pre * (n_pre + 1) ÷ 2) = n_pre * (n_pre + 1)).
  { destruct (Z.Even_or_Odd n_pre) as [[k Hk] | [k Hk]].
    - subst n_pre. replace ((2 * k) * (2 * k + 1)) with ((k * (2 * k + 1)) * 2) by ring.
      rewrite Z.quot_mul by lia. ring.
    - subst n_pre. replace (2 * k + 1 + 1) with (2 * (k + 1)) by ring.
      replace ((2 * k + 1) * (2 * (k + 1))) with (((2 * k + 1) * (k + 1)) * 2) by ring.
      rewrite Z.quot_mul by lia. ring. }
  apply Nat2Z.inj.
  rewrite !Nat2Z.inj_mul, !Nat2Z.inj_add.
  rewrite !Z2Nat.id by assumption.
  lia.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  pre_process.
  entailer!.
  apply proof_of_sum_to_n_return_wit_1_split_goal_1; assumption.
Qed.
