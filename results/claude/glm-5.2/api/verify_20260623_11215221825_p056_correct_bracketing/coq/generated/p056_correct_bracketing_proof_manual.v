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
From SimpleC.EE.CAV.verify_20260623_11215221825_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

(* Helper lemmas. *)

Lemma angle_level_upto_0 : forall l, angle_level_upto 0 l = 0.
Proof. intros. reflexivity. Qed.

Lemma angle_nonnegative_prefix_0 : forall l, angle_nonnegative_prefix 0 l.
Proof. intros. unfold angle_nonnegative_prefix. intros. lia. Qed.

Lemma angle_level_upto_S : forall i l,
  0 <= i ->
  angle_level_upto (i + 1) l =
  angle_level_upto i l + angle_delta (Znth i l 0).
Proof.
  intros. unfold angle_level_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma Znth_app_l_in_bounds : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  Znth i (l ++ cons 0 nil) 0 = Znth i l 0.
Proof.
  intros. unfold Znth.
  rewrite app_nth1; auto.
  rewrite Zlength_correct in H.
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma problem_56_pre_Znth : forall l i,
  0 <= i < Zlength l ->
  problem_56_pre l ->
  Znth i l 0 = 60 \/ Znth i l 0 = 62.
Proof.
  intros l i Hi Hpre. unfold problem_56_pre in Hpre.
  rewrite Forall_forall in Hpre.
  apply Hpre. unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in Hi.
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma angle_nonnegative_prefix_extend : forall i l,
  0 <= i ->
  angle_nonnegative_prefix i l ->
  0 <= angle_level_upto (i + 1) l ->
  angle_nonnegative_prefix (i + 1) l.
Proof.
  intros i l Hi Hpre Hlev. unfold angle_nonnegative_prefix in *.
  intros k Hk.
  destruct (Z.eq_dec k i).
  - subst k. exact Hlev.
  - apply Hpre. lia.
Qed.

Lemma angle_delta_60 : angle_delta 60 = 1.
Proof. reflexivity. Qed.

Lemma angle_delta_62 : angle_delta 62 = -1.
Proof. reflexivity. Qed.

(* Manual proof obligations. *)

Lemma proof_of_p056_correct_bracketing_entail_wit_1
  : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
  apply angle_nonnegative_prefix_0.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1
  : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hfalse : False).
  { assert (Hin : 0 <= i < Zlength l) by lia.
    rewrite Znth_app_l_in_bounds in H0, H1 by exact Hin.
    destruct (problem_56_pre_Znth l i Hin H12) as [Heq | Heq].
    - apply H1. exact Heq.
    - apply H0. exact Heq. }
  destruct Hfalse.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2
  : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hin : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_l_in_bounds in H0 by exact Hin.
  assert (Hlev : angle_level_upto (i + 1) l = level - 1).
  { rewrite angle_level_upto_S by lia.
    rewrite H0, angle_delta_62. lia. }
  entailer!.
  apply angle_nonnegative_prefix_extend.
  - lia.
  - assumption.
  - rewrite Hlev. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3
  : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hin : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_l_in_bounds in H0 by exact Hin.
  assert (Hlev : angle_level_upto (i + 1) l = level + 1).
  { rewrite angle_level_upto_S by lia.
    rewrite H0, angle_delta_60. lia. }
  entailer!.
  apply angle_nonnegative_prefix_extend.
  - lia.
  - assumption.
  - rewrite Hlev. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1
  : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia. subst i.
  entailer!.
  unfold problem_56_spec, bool_of.
  split.
  - intros _. unfold angle_balanced. rewrite H4. split.
    + rewrite <- H5. exact H.
    + exact H8.
  - intros _. simpl. reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2
  : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia. subst i.
  entailer!.
  unfold problem_56_spec, bool_of.
  split.
  - simpl. intros Hcontr. discriminate.
  - intros [Hbal _].
    rewrite H4 in Hbal.
    rewrite <- H5 in Hbal.
    apply H in Hbal. contradiction.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3
  : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hin : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_l_in_bounds in H0 by exact Hin.
  entailer!.
  unfold problem_56_spec, bool_of.
  split.
  - simpl. intros Hcontr. discriminate.
  - intros [_ Hprefix].
    unfold angle_nonnegative_prefix in Hprefix.
    rewrite H6 in Hprefix.
    assert (Hk : 0 <= i < len) by lia.
    specialize (Hprefix i Hk).
    rewrite angle_level_upto_S in Hprefix by lia.
    rewrite H0, angle_delta_62 in Hprefix. lia.
Qed.
