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
From SimpleC.EE.CAV.verify_20260717_16103923748_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260717_16103923748_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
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
  assert (Hn_nonneg : 0 <= n_pre) by (destruct n_pre; simpl in PreH1; lia).
  remember ((n_pre * (n_pre + 1)) ÷ 2) as q eqn:Eq.
  assert (Hq_nonneg : 0 <= q) by (rewrite Eq; apply Z.quot_pos; lia).
  apply Nat2Z.inj.
  repeat rewrite Nat2Z.inj_mul.
  rewrite Nat2Z.inj_add.
  rewrite Z2Nat.id by exact Hq_nonneg.
  rewrite Z2Nat.id by exact Hn_nonneg.
  assert (Heven : Z.even (n_pre * (n_pre + 1)) = true).
  {
    rewrite Z.even_mul.
    destruct (Z.even n_pre) eqn:En.
    - reflexivity.
    - replace (n_pre + 1) with (Z.succ n_pre) by lia.
      rewrite Z.even_succ.
      rewrite Zodd_even_bool.
      rewrite En.
      reflexivity.
  }
  assert (Hmod : (n_pre * (n_pre + 1)) mod 2 = 0).
  { rewrite Zmod_even, Heven. reflexivity. }
  assert (Hrem : Z.rem (n_pre * (n_pre + 1)) 2 = 0).
  {
    apply (proj2 (Z.rem_mod_eq_0 (n_pre * (n_pre + 1)) 2 ltac:(lia))).
    exact Hmod.
  }
  assert (Hdiv : n_pre * (n_pre + 1) = 2 * q).
  {
    pose proof (Z.quot_rem (n_pre * (n_pre + 1)) 2 ltac:(lia)) as Hqr.
    rewrite Hrem in Hqr.
    lia.
  }
  assert (Hqdiv : q = 2 * q ÷ 2).
  {
    assert (Hmodq : (q * 2) mod 2 = 0) by apply Z_mod_mult.
    assert (Hremq : Z.rem (q * 2) 2 = 0).
    {
      apply (proj2 (Z.rem_mod_eq_0 (q * 2) 2 ltac:(lia))).
      exact Hmodq.
    }
    pose proof (Z.quot_rem' (q * 2) 2) as H.
    rewrite Hremq in H.
    lia.
  }
  rewrite Hqdiv.
  rewrite Hdiv.
  reflexivity.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  left.
  intros n_pre PreH1 PreH2 PreH3.
  pre_process.
  entailer!.
  exact (proof_of_sum_to_n_return_wit_1_split_goal_1 n_pre PreH1 PreH2 PreH3).
Qed.
