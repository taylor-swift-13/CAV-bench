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
From SimpleC.EE.CAV.verify_20260716_11102611121_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260716_11102611121_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_1 : iscuber_entail_wit_2_split_goal_1.
Proof.
  intros; split.
  - destruct (Z.eq_dec i 0).
    + subst; congruence.
    + apply PreH9 with (j := 0); lia.
  - intros H; replace (i + 1 - 1) with i in H by lia;
    apply PreH1; exact (eq_trans H (eq_sym PreH2)).
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_2 : iscuber_entail_wit_2_split_goal_2.
Proof.
  pre_process; entailer!.
Qed.

Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  left; pre_process; entailer!; intros j Hj;
  destruct (Z.eq_dec j i); subst;
  [congruence | apply PreH9; lia].
Qed.

Lemma proof_of_iscuber_return_wit_1_split_goal_1 : iscuber_return_wit_1_split_goal_1.
Proof.
  pre_process; entailer!; unfold problem_77_spec_z; split.
  - intros H; contradiction.
  - apply (abs_no_cube_root a_pre i); [lia | exact PreH7].
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  pre_process; entailer!; unfold problem_77_spec_z; split.
  - intros H; contradiction.
  - apply (abs_no_cube_root a_pre i); [lia | exact PreH7].
Qed.

Lemma proof_of_iscuber_return_wit_2_split_goal_1 : iscuber_return_wit_2_split_goal_1.
Proof.
  pre_process; entailer!; unfold problem_77_spec_z; split.
  - intros _; apply (abs_cube_root a_pre i); exact (eq_trans PreH1 PreH2).
  - intros [x Hx] H; discriminate H.
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  pre_process; entailer!; unfold problem_77_spec_z; split.
  - intros _; apply (abs_cube_root a_pre i); exact (eq_trans PreH1 PreH2).
  - intros [x Hx] H; discriminate H.
Qed.
