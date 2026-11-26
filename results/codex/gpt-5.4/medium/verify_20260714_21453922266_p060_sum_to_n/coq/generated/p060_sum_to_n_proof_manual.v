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
From SimpleC.EE.CAV.verify_20260714_21453922266_p060_sum_to_n Require Import p060_sum_to_n_goal.
From SimpleC.EE.CAV.verify_20260714_21453922266_p060_sum_to_n Require Import p060_sum_to_n_proof_auto.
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
  intros n_pre _ Hn _.
  unfold problem_60_spec_z, problem_60_spec.
  assert (Hnn : 0 <= n_pre) by lia.
  assert (Hprod_nonneg : 0 <= n_pre * (n_pre + 1)) by lia.
  rewrite (Z.quot_div_nonneg (n_pre * (n_pre + 1)) 2) by lia.
  rewrite Z2Nat.inj_div by lia.
  rewrite Z2Nat.inj_mul by lia.
  rewrite Z2Nat.inj_add by lia.
  change (Z.to_nat 1) with (1%nat).
  change (Z.to_nat 2) with (2%nat).
  set (n := Z.to_nat n_pre).
  destruct (Nat.Even_or_Odd n) as [[k Hk] | [k Hk]].
  - subst n.
    rewrite Hk.
    replace ((((2 * k) * (2 * k + 1)) / 2)%nat) with ((k * (2 * k + 1))%nat).
    2:{
      replace (((2 * k) * (2 * k + 1))%nat) with (((k * (2 * k + 1)) * 2)%nat) by lia.
      rewrite Nat.div_mul by lia.
      reflexivity.
    }
    nia.
  - subst n.
    rewrite Hk.
    replace ((((2 * k + 1) * ((2 * k + 1) + 1)) / 2)%nat) with (((2 * k + 1) * (k + 1))%nat).
    2:{
      replace (((2 * k + 1) * ((2 * k + 1) + 1))%nat) with ((((2 * k + 1) * (k + 1)) * 2)%nat) by lia.
      rewrite Nat.div_mul by lia.
      reflexivity.
    }
    replace (((2 * k + 1) + 1)%nat) with ((2 * (k + 1))%nat) by lia.
    nia.
Qed.

Lemma proof_of_sum_to_n_return_wit_1 : sum_to_n_return_wit_1.
Proof.
  left.
  intros n_pre PreH1 PreH2 PreH3.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply proof_of_sum_to_n_return_wit_1_split_goal_1; auto.
Qed.
