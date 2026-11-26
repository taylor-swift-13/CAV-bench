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
From SimpleC.EE.CAV.verify_20260707_1847352453_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260707_1847352453_p049_modp Require Import p049_modp_proof_auto.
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
    by (rewrite PreH4; apply Z.rem_bound_pos_pos; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  assert (Hout : 0 <= out < p_pre)
    by (rewrite PreH4; apply Z.rem_bound_pos_pos; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  pre_process.
  assert (Hout : 0 <= out < p_pre)
    by (rewrite PreH4; apply Z.rem_bound_pos_pos; lia).
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  rewrite Z.pow_0_r.
  assert (Hrem : Z.rem 1 p_pre = 1) by (apply Z.rem_small_iff; lia).
  rewrite Hrem.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  unfold modp_entail_wit_1.
  right.
  intros.
  split_pure_spatial.
  - entailer!.
  - dump_pre_spatial.
    rewrite Z.pow_0_r.
    assert (Hrem : Z.rem 1 p_pre = 1) by (apply Z.rem_small_iff; lia).
    rewrite Hrem.
    reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  rewrite PreH4.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_1_r.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  unfold modp_entail_wit_2.
  right.
  intros.
  split_pure_spatial.
  - entailer!.
  - dump_pre_spatial.
    rewrite PreH4.
    rewrite Z.mul_rem_idemp_l by lia.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    reflexivity.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  assert (Hi : i = n_pre) by lia.
  subst i.
  unfold problem_49_spec.
  intro Hpre.
  rewrite PreH4.
  rewrite Z.rem_mod_nonneg by lia.
  reflexivity.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - dump_pre_spatial.
    assert (Hi : i = n_pre) by lia.
    subst i.
    unfold problem_49_spec.
    intro Hpre.
    rewrite PreH4.
    rewrite Z.rem_mod_nonneg by lia.
    reflexivity.
Qed.
