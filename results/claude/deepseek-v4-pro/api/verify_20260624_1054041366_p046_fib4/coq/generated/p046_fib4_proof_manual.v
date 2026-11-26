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
From SimpleC.EE.CAV.verify_20260624_1054041366_p046_fib4 Require Import p046_fib4_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p046_fib4.
Local Open Scope sac.

Lemma fib4_0 : fib4 0 = 0.
Proof. unfold fib4; simpl; reflexivity. Qed.

Lemma fib4_1 : fib4 1 = 0.
Proof. unfold fib4; simpl; reflexivity. Qed.

Lemma fib4_2 : fib4 2 = 2.
Proof. unfold fib4; simpl; reflexivity. Qed.

Lemma fib4_3 : fib4 3 = 0.
Proof. unfold fib4; simpl; reflexivity. Qed.

Lemma fib4_recurrence : forall (n : Z),
  4 <= n ->
  fib4 n = fib4 (n - 1) + fib4 (n - 2) + fib4 (n - 3) + fib4 (n - 4).
Proof.
  intros n Hn.
  unfold fib4.
  simpl.
  destruct (Z.eqb_spec n 0); [lia|].
  destruct (Z.eqb_spec n 1); [lia|].
  destruct (Z.eqb_spec n 2); [lia|].
  destruct (Z.eqb_spec n 3); [lia|].
  unfold fib4.
  f_equal.
Qed.

Lemma proof_of_p046_fib4_safety_wit_14 : p046_fib4_safety_wit_14.
Proof.
  pre_process.
  unfold fib4_step_int_range in H3.
  assert (Hrange : 4 <= i <= n_pre) by lia.
  specialize (H3 i Hrange).
  destruct H3 as [[_ Hhi] [[_ Hhi2] [_ Hhi3]]].
  split_pures.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. exact Hhi3.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. exact Hhi3.
Qed.

Lemma proof_of_p046_fib4_safety_wit_15 : p046_fib4_safety_wit_15.
Proof.
  pre_process.
  unfold fib4_step_int_range in H3.
  assert (Hrange : 4 <= i <= n_pre) by lia.
  specialize (H3 i Hrange).
  destruct H3 as [[_ Hhi] [[_ Hhi2] [_ Hhi3]]].
  split_pures.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. exact Hhi2.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. exact Hhi2.
Qed.

Lemma proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Proof.
  pre_process.
  unfold fib4_step_int_range in H3.
  assert (Hrange : 4 <= i <= n_pre) by lia.
  specialize (H3 i Hrange).
  destruct H3 as [[_ Hhi] [[_ Hhi2] [_ Hhi3]]].
  split_pures.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. exact Hhi.
  - dump_pre_spatial. rewrite H6, H7, H8, H9. exact Hhi.
Qed.

Lemma proof_of_p046_fib4_safety_wit_17 : p046_fib4_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. exact H7.
  - dump_pre_spatial. exact H1.
  - dump_pre_spatial. exact H0.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. rewrite fib4_0. reflexivity.
  - dump_pre_spatial. rewrite fib4_1. reflexivity.
  - dump_pre_spatial. rewrite fib4_2. reflexivity.
  - dump_pre_spatial. rewrite fib4_3. reflexivity.
Qed.

Lemma proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. exact H2.
  - dump_pre_spatial. exact H3.
  - dump_pre_spatial. exact H1.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. rewrite H7. reflexivity.
  - dump_pre_spatial. rewrite H8. reflexivity.
  - dump_pre_spatial. rewrite H9. reflexivity.
  - dump_pre_spatial. rewrite H6, H7, H8, H9.
    assert (Hrec : fib4 i = fib4 (i - 1) + fib4 (i - 2) + fib4 (i - 3) + fib4 (i - 4)).
    { apply fib4_recurrence. lia. }
    rewrite Hrec.
    ring.
Qed.

Lemma proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_46_spec.
    assert (i = n_pre + 1) by lia.
    subst i.
    split.
    + unfold problem_46_pre in H1. lia.
    + replace (n_pre + 1 - 1) with n_pre by lia.
      exact H8.
Qed.

Lemma proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + unfold problem_46_pre in H5. lia.
    + subst n_pre. reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + unfold problem_46_pre in H5. lia.
    + subst n_pre. reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + unfold problem_46_pre in H5. lia.
    + subst n_pre. reflexivity.
Qed.

Lemma proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_46_spec.
    split.
    + unfold problem_46_pre in H3. lia.
    + subst n_pre. reflexivity.
Qed.
