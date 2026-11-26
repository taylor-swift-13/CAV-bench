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
From SimpleC.EE.CAV.verify_20260714_21324719095_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260714_21324719095_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  intros.
  entailer!.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  intros.
  entailer!.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  left.
  intros.
  eapply derivable1s_truep_intros.
  - apply derivable1s_coq_prop_r.
    rewrite PreH1, PreH2.
    assert (0 <= Z.rem (Zabs a_pre) 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (0 <= Z.rem (Zabs b_pre) 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (Z.rem (Zabs a_pre) 10 * Z.rem (Zabs b_pre) 10 <= 81) by nia.
    eapply Z.le_trans; [exact H1 | lia].
  - apply derivable1s_coq_prop_r.
    rewrite PreH1, PreH2.
    assert (0 <= Z.rem (Zabs a_pre) 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (0 <= Z.rem (Zabs b_pre) 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (0 <= Z.rem (Zabs a_pre) 10 * Z.rem (Zabs b_pre) 10) by nia.
    lia.
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  left.
  intros.
  entailer!.
  unfold problem_97_spec.
  subst.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  reflexivity.
Qed.
