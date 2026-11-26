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
From SimpleC.EE.CAV.verify_20260708_13333319630_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260708_13333319630_p049_modp Require Import p049_modp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p049_modp.
Local Open Scope sac.

Lemma proof_of_modp_safety_wit_5_split_goal_1 : modp_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  assert (Hout : 0 <= out < p_pre)
    by (rewrite PreH4; apply Z.rem_bound_pos; [apply Z.pow_nonneg; lia | lia]).
  destruct Hout as [Hout_nonneg Hout_lt].
  entailer!.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  assert (Hout : 0 <= out < p_pre)
    by (rewrite PreH4; apply Z.rem_bound_pos; [apply Z.pow_nonneg; lia | lia]).
  destruct Hout as [Hout_nonneg Hout_lt].
  entailer!.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  left.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  pre_process.
  assert (Hout : 0 <= out < p_pre)
    by (rewrite PreH4; apply Z.rem_bound_pos; [apply Z.pow_nonneg; lia | lia]).
  destruct Hout as [Hout_nonneg Hout_lt].
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  rewrite Z.pow_0_r.
  rewrite Z.rem_small by lia.
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  right.
  intros p_pre n_pre PreH1 PreH2 PreH3 PreH4 PreH5.
  pre_process.
  rewrite Z.pow_0_r.
  rewrite Z.rem_small by lia.
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  assert (Hpow : 2 ^ (i + 1) = 2 ^ i * 2)
    by (replace (i + 1) with (Z.succ i) by lia; rewrite Z.pow_succ_r by lia; ring).
  rewrite PreH4.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite Hpow.
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  pre_process.
  assert (Hpow : 2 ^ (i + 1) = 2 ^ i * 2)
    by (replace (i + 1) with (Z.succ i) by lia; rewrite Z.pow_succ_r by lia; ring).
  rewrite PreH4.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite Hpow.
  entailer!.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  subst i.
  assert (Hspec : problem_49_spec n_pre p_pre out).
  { unfold problem_49_spec.
    intros [Hn Hp].
    pose proof (Z.pow_nonneg 2 n_pre ltac:(lia)) as Hpow_nonneg.
    pose proof (Z.rem_mod_nonneg (2 ^ n_pre) p_pre Hpow_nonneg ltac:(lia)) as Hrem.
    rewrite PreH4.
    rewrite Hrem.
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  right.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  split_pure_spatial.
  - entailer!.
  - rewrite <- truep_andp_left_equiv.
    exact (proof_of_modp_return_wit_1_split_goal_1
             p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.
