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
From SimpleC.EE.CAV.proof_20260715_23272627240_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.proof_20260715_23272627240_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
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
  rewrite zdiv_equiv by lia.
  remember (Z.to_nat n_pre) as m eqn:Hm.
  assert (Hquot : Z.to_nat (n_pre * (n_pre + 1) / 2) = (m * (m + 1) / 2)%nat).
  {
    subst m.
    rewrite Z2Nat.inj_div by lia.
    rewrite Z2Nat.inj_mul by lia.
    rewrite Z2Nat.inj_add by lia.
    reflexivity.
  }
  pose proof (f_equal (fun x => (2 * x)%nat) Hquot) as Hlhs.
  eapply eq_trans.
  - exact Hlhs.
  - destruct (Nat.even m) eqn:Heven.
    + apply Nat.even_spec in Heven.
    destruct Heven as [k Hk].
    rewrite Hk.
    replace ((2 * k * (2 * k + 1)) / 2)%nat with (k * (2 * k + 1))%nat.
    2: {
      replace (2 * k * (2 * k + 1))%nat with ((k * (2 * k + 1)) * 2)%nat by lia.
      rewrite Nat.mul_comm.
      symmetry.
      apply Nat.div_mul.
      discriminate.
    }
    replace (2 * k * (2 * k + 1))%nat with (2 * (k * (2 * k + 1)))%nat by lia.
    reflexivity.
    + assert (Hodd : Nat.odd m = true).
    { rewrite <- Nat.negb_even. now rewrite Heven. }
    apply Nat.odd_spec in Hodd.
    destruct Hodd as [k Hk].
    rewrite Hk.
    replace (((2 * k + 1) * ((2 * k + 1) + 1)) / 2)%nat with ((2 * k + 1) * (k + 1))%nat.
    2: {
      replace ((2 * k + 1) * ((2 * k + 1) + 1))%nat with (((2 * k + 1) * (k + 1)) * 2)%nat by lia.
      rewrite Nat.mul_comm.
      symmetry.
      apply Nat.div_mul.
      discriminate.
    }
    replace ((2 * k + 1) * ((2 * k + 1) + 1))%nat with (2 * ((2 * k + 1) * (k + 1)))%nat by lia.
    reflexivity.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_sum_to_n_return_wit_1_split_goal_1; assumption.
Qed.
