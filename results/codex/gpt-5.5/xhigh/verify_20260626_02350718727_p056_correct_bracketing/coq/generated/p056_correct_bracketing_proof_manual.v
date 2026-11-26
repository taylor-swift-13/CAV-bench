Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260626_02350718727_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_safety_wit_4 : p056_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  subst level.
  entailer!.
  unfold angle_level_upto.
  assert (Hbound: forall n l0, angle_level_upto_nat n l0 <= Z.of_nat n).
  {
    induction n; intros l0; simpl.
    - lia.
    - specialize (IHn l0).
      unfold angle_delta.
      destruct (Z.eqb (Znth (Z.of_nat n) l0 0) 60);
        destruct (Z.eqb (Znth (Z.of_nat n) l0 0) 62); lia.
  }
  specialize (Hbound (Z.to_nat i) l).
  rewrite Z2Nat.id in Hbound by lia.
  lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold angle_nonnegative_prefix.
  intros k Hk.
  lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process; entailer!.
  rewrite app_Znth1 in H by (rewrite H5; lia).
  rewrite H10.
  unfold angle_level_upto.
  assert (Hstep : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hstep; simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  unfold angle_delta.
  rewrite H.
  simpl.
  lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process; entailer!.
  rewrite app_Znth1 in H by (rewrite H6; lia).
  rewrite H11.
  unfold angle_level_upto.
  assert (Hstep : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hstep; simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  unfold angle_delta.
  rewrite H.
  simpl.
  lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process; entailer!.
  rewrite app_Znth1 in H by (rewrite H6; lia).
  rewrite app_Znth1 in H0 by (rewrite H6; lia).
  rewrite H11.
  unfold angle_level_upto.
  assert (Hstep : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hstep; simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  unfold angle_delta.
  destruct (Z.eqb_spec (Znth i l 0) 60); [contradiction|].
  destruct (Z.eqb_spec (Znth i l 0) 62); [contradiction|].
  lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3 : p056_correct_bracketing_entail_wit_3.
Proof.
  pre_process; entailer!.
  unfold problem_56_spec, bool_of.
  simpl.
  split; intros Hbal.
  - discriminate Hbal.
  - destruct Hbal as [_ Hprefix].
    unfold angle_nonnegative_prefix in Hprefix.
    specialize (Hprefix i).
    assert (0 <= i < Zlength l) by (rewrite H4; lia).
    specialize (Hprefix H10).
    rewrite <- H8 in Hprefix.
    lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_4 : p056_correct_bracketing_entail_wit_4.
Proof.
  pre_process; entailer!.
  unfold angle_nonnegative_prefix.
  intros k Hk.
  destruct (Z_lt_ge_dec k i).
  - apply H9. lia.
  - assert (k = i) by lia.
    subst k.
    rewrite <- H8.
    lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_5 : p056_correct_bracketing_entail_wit_5.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  entailer!.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_6 : p056_correct_bracketing_entail_wit_6.
Proof.
  pre_process; entailer!.
  unfold problem_56_spec, bool_of.
  simpl.
  split; intros Hbal.
  - discriminate Hbal.
  - destruct Hbal as [Htotal _].
    subst level.
    rewrite H2 in Htotal.
    contradiction.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_7 : p056_correct_bracketing_entail_wit_7.
Proof.
  pre_process; entailer!.
  unfold problem_56_spec, bool_of.
  simpl.
  split; intros _.
  - split.
    + subst level. rewrite H2. symmetry. assumption.
    + rewrite H2. assumption.
  - reflexivity.
Qed.
