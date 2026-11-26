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
From SimpleC.EE.CAV.verify_20260721_16562426815_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260721_16562426815_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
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
  unfold problem_60_spec_z, problem_60_spec, problem_60_pre_z, problem_60_pre.
  apply Nat2Z.inj.
  rewrite !Nat2Z.inj_mul.
  rewrite Nat2Z.inj_add.
  assert (Hn : 0 <= n_pre) by lia.
  assert (Hprod : 0 <= n_pre * (n_pre + 1)) by nia.
  assert (Hdiv : 0 <= n_pre * (n_pre + 1) ÷ 2).
  { apply (Z.quot_le_lower_bound (n_pre * (n_pre + 1)) 2 0).
    - lia.
    - nia. }
  rewrite (Z2Nat.id n_pre Hn).
  rewrite (Z2Nat.id (n_pre * (n_pre + 1) ÷ 2) Hdiv).
  assert (Heven : Z.Even (n_pre * (n_pre + 1))).
  { destruct (Z.Even_or_Odd n_pre) as [[k Hk] | [k Hk]].
    - subst n_pre. exists (k * (2 * k + 1)). lia.
    - subst n_pre. exists ((2 * k + 1) * (k + 1)). lia. }
  assert (Hrem0 : (n_pre * (n_pre + 1)) % 2 = 0).
  { destruct Heven as [w Hw].
    rewrite Hw.
    pose proof Z.quot_rem (2 * w) 2 ltac:(lia) as Hqr.
    assert (Hw_quot : (2 * w) ÷ 2 = w) by (rewrite Z.mul_comm; apply Z.quot_mul; lia).
    lia. }
  pose proof (proj2 (Z.quot_exact (n_pre * (n_pre + 1)) 2 ltac:(lia)) Hrem0) as Hid.
  lia.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  pre_process.
  entailer!.
  exact (proof_of_sum_to_n_return_wit_1_split_goal_1 n_pre PreH1 PreH2 PreH3).
Qed.

