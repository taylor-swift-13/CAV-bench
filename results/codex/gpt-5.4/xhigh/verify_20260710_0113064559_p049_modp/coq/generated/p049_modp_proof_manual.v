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
From SimpleC.EE.CAV.verify_20260710_0113064559_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260710_0113064559_p049_modp Require Import p049_modp_proof_auto.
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
  unfold modp_safety_wit_5_split_goal_1.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply derivable1s_coq_prop_r.
  destruct PreH5 as [_ Hp_pos].
  assert (Hp : 0 < p_pre) by lia.
  assert (Hpow : 0 <= 2 ^ i) by (apply Z.pow_nonneg; lia).
  rewrite PreH4.
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre Hpow Hp) as Hrem.
  assert (Hbound : Z.rem (2 ^ i) p_pre * 2 < p_pre * 2) by nia.
  apply Z.lt_le_incl.
  eapply Z.lt_le_trans.
  - exact Hbound.
  - exact PreH9.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  unfold modp_safety_wit_5_split_goal_2.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply derivable1s_coq_prop_r.
  destruct PreH5 as [_ Hp_pos].
  assert (Hp : 0 < p_pre) by lia.
  assert (Hpow : 0 <= 2 ^ i) by (apply Z.pow_nonneg; lia).
  rewrite PreH4.
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre Hpow Hp) as Hrem.
  nia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  unfold modp_safety_wit_5.
  left.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply _derivable1_andp_intros.
  - exact (proof_of_modp_safety_wit_5_split_goal_1 p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
  - exact (proof_of_modp_safety_wit_5_split_goal_2 p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  unfold modp_entail_wit_1_split_goal_1.
  intros p_pre n_pre PreH1 PreH2 PreH3 PreH4 PreH5.
  apply derivable1s_coq_prop_r.
  cbn.
  symmetry.
  apply Z.rem_1_l.
  lia.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  unfold modp_entail_wit_1.
  right.
  intros p_pre n_pre PreH1 PreH2 PreH3 PreH4 PreH5.
  apply _derivable1_andp_intros.
  - exact (proof_of_modp_entail_wit_1_split_goal_1 p_pre n_pre PreH1 PreH2 PreH3 PreH4 PreH5).
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  unfold modp_entail_wit_2_split_goal_1.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply derivable1s_coq_prop_r.
  destruct PreH5 as [_ Hp_pos].
  assert (Hp : p_pre <> 0) by lia.
  rewrite PreH4.
  rewrite Z.mul_rem_idemp_l by lia.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z.pow_succ_r by lia.
  replace (2 * 2 ^ i) with (2 ^ i * 2) by ring.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  unfold modp_entail_wit_2.
  right.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply _derivable1_andp_intros.
  - exact (proof_of_modp_entail_wit_2_split_goal_1 p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  unfold modp_return_wit_1_split_goal_1.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply derivable1s_coq_prop_r.
  unfold problem_49_spec.
  intros _.
  destruct PreH5 as [_ Hp_pos].
  assert (Hp : 0 < p_pre) by lia.
  assert (Hpow : 0 <= 2 ^ n_pre) by (apply Z.pow_nonneg; lia).
  assert (Hi : i = n_pre) by lia.
  subst i.
  rewrite PreH4.
  apply Z.rem_mod_nonneg; assumption.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  unfold modp_return_wit_1.
  left.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  apply _derivable1_andp_intros.
  - exact (proof_of_modp_return_wit_1_split_goal_1 p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
  - apply derivable1_andp_elim2.
Qed.
