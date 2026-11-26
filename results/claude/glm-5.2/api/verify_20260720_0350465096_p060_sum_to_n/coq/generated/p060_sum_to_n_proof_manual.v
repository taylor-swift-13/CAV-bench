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
From SimpleC.EE.CAV.verify_20260720_0350465096_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260720_0350465096_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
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
  (* Goal (nat): 2 * Z.to_nat (n_pre*(n_pre+1) ÷ 2) = Z.to_nat n_pre * (Z.to_nat n_pre + 1) *)
  assert (Hn0 : 0 <= n_pre) by lia.
  assert (Hnp1 : 0 <= n_pre + 1) by lia.
  assert (Hprod : 0 <= n_pre * (n_pre + 1)) by nia.
  assert (H2 : 2 <> 0) by lia.
  assert (Hk0 : 0 <= n_pre * (n_pre + 1) ÷ 2) by (apply Z.quot_pos; nia).
  (* n*(n+1) is even: Z.rem (n*(n+1)) 2 = 0 *)
  assert (Hrem : Z.rem (n_pre * (n_pre + 1)) 2 = 0).
  { remember (n_pre ÷ 2) as q eqn:Hq.
    assert (Hb : 0 <= Z.rem n_pre 2 < 2) by (apply Z.rem_bound_pos; lia).
    destruct (Z.eq_dec (Z.rem n_pre 2) 0) as [Hz | Hnz].
    - (* Z.rem n 2 = 0, so n = 2*q, n*(n+1) = 2 * (q*(n+1)) *)
      assert (Hn' : n_pre = 2 * q) by
        (assert (Hnq : n_pre = 2 * q + Z.rem n_pre 2) by (rewrite Hq; apply Z.quot_rem');
         rewrite Hz in Hnq; lia).
      subst n_pre.
      replace (2 * q * (2 * q + 1)) with (q * (2 * q + 1) * 2) by ring.
      apply Z.rem_mul. exact H2.
    - (* Z.rem n 2 = 1, so n = 2*q+1, n+1 = 2*(q+1), n*(n+1) = 2 * (n*(q+1)) *)
      assert (Hone : Z.rem n_pre 2 = 1) by lia.
      assert (Hn' : n_pre = 2 * q + 1) by
        (assert (Hnq : n_pre = 2 * q + Z.rem n_pre 2) by (rewrite Hq; apply Z.quot_rem');
         rewrite Hone in Hnq; lia).
      subst n_pre.
      replace ((2 * q + 1) * (2 * q + 1 + 1)) with ((2 * q + 1) * (q + 1) * 2) by ring.
      apply Z.rem_mul. exact H2. }
  (* Exact division: 2 * (n*(n+1) ÷ 2) = n*(n+1) *)
  assert (HZ : 2 * (n_pre * (n_pre + 1) ÷ 2) = n_pre * (n_pre + 1)).
  { assert (Hqr : n_pre * (n_pre + 1) = 2 * (n_pre * (n_pre + 1) ÷ 2) + Z.rem (n_pre * (n_pre + 1)) 2) by apply Z.quot_rem'.
    rewrite Hrem in Hqr. lia. }
  (* Transport the nat goal to Z, then conclude with HZ. *)
  apply Nat2Z.inj.
  rewrite Nat2Z.inj_mul.
  rewrite Nat2Z.inj_mul.
  rewrite Nat2Z.inj_add.
  rewrite !Z2Nat.id by assumption.
  simpl. exact HZ.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  pre_process.
  entailer!.
  apply proof_of_sum_to_n_return_wit_1_split_goal_1; assumption.
Qed.
