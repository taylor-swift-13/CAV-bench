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
From SimpleC.EE.CAV.verify_20260630_14134719920_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

(* Helper lemmas about fibfib *)

Lemma fibfib_nat_0 : fibfib_nat 0 = 0%nat.
Proof. reflexivity. Qed.

Lemma fibfib_nat_1 : fibfib_nat 1 = 0%nat.
Proof. reflexivity. Qed.

Lemma fibfib_nat_2 : fibfib_nat 2 = 1%nat.
Proof. reflexivity. Qed.

Lemma fibfib_0 : fibfib 0 = 0.
Proof. unfold fibfib. simpl. reflexivity. Qed.

Lemma fibfib_1 : fibfib 1 = 0.
Proof. unfold fibfib. simpl. reflexivity. Qed.

Lemma fibfib_2 : fibfib 2 = 1.
Proof. unfold fibfib. simpl. reflexivity. Qed.

Lemma fibfib_nat_recurrence : forall n, (3 <= n)%nat ->
  fibfib_nat n = (fibfib_nat (n-1) + fibfib_nat (n-2) + fibfib_nat (n-3))%nat.
Proof.
  intros n H.
  destruct n as [|[|[|k]]].
  - lia.
  - lia.
  - lia.
  - simpl. rewrite Nat.sub_0_r. reflexivity.
Qed.

Lemma fibfib_recurrence : forall n, 3 <= n ->
  fibfib n = fibfib (n-1) + fibfib (n-2) + fibfib (n-3).
Proof.
  intros n H.
  unfold fibfib.
  assert (Hn_nat : (3 <= Z.to_nat n)%nat) by lia.
  rewrite (fibfib_nat_recurrence (Z.to_nat n) Hn_nat).
  rewrite !Nat2Z.inj_add.
  rewrite (Z2Nat.inj_sub n 1) by lia.
  rewrite (Z2Nat.inj_sub n 2) by lia.
  rewrite (Z2Nat.inj_sub n 3) by lia.
  simpl.
  reflexivity.
Qed.

(* Safety witness 11: a+b+c is within INT range *)
Lemma proof_of_p063_fibfib_safety_wit_11 : p063_fibfib_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H9.
    specialize (H9 i).
    edestruct H9 as [_ Hsum_bounds].
    { lia. }
    destruct Hsum_bounds as [Hsum_low Hsum_high].
    rewrite H4, H5, H6.
    exact Hsum_high.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H9.
    specialize (H9 i).
    edestruct H9 as [_ Hsum_bounds].
    { lia. }
    destruct Hsum_bounds as [Hsum_low Hsum_high].
    rewrite H4, H5, H6.
    exact Hsum_low.
Qed.

(* Safety witness 12: a+b is within INT range *)
Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H9.
    specialize (H9 i).
    edestruct H9 as [Hfib_bounds _].
    { lia. }
    destruct Hfib_bounds as [Hsum_low Hsum_high].
    rewrite H4, H5.
    exact Hsum_high.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H9.
    specialize (H9 i).
    edestruct H9 as [Hfib_bounds _].
    { lia. }
    destruct Hfib_bounds as [Hsum_low Hsum_high].
    rewrite H4, H5.
    exact Hsum_low.
Qed.

(* Safety witness 13: i+1 is within INT range *)
Lemma proof_of_p063_fibfib_safety_wit_13 : p063_fibfib_safety_wit_13.
Proof.
  pre_process.
Qed.

(* Entail witness 1: invariant holds at loop entry (i=3) *)
Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
  eexists.
  split_pure_spatial.
  - auto.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite fibfib_0. reflexivity.
    + dump_pre_spatial. rewrite fibfib_1. reflexivity.
    + dump_pre_spatial. rewrite fibfib_2. reflexivity.
    + dump_pre_spatial. compute. lia.
    + dump_pre_spatial. compute. lia.
    + dump_pre_spatial. assumption.
Qed.

(* Entail witness 2: invariant holds after loop body *)
Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    rewrite H4, H5.
    rewrite Z.add_sub_assoc, Z.sub_add.
    reflexivity.
  - dump_pre_spatial.
    rewrite H4, H5, H6.
    rewrite Z.add_sub_assoc, Z.sub_add.
    reflexivity.
  - dump_pre_spatial.
    rewrite H4, H5, H6.
    rewrite fibfib_recurrence; [reflexivity|lia].
  - dump_pre_spatial.
    rewrite H4, H5, H6.
    unfold fibfib_step_int_range in H9.
    specialize (H9 i).
    edestruct H9 as [_ Hsum_bounds].
    { lia. }
    destruct Hsum_bounds as [Hsum_low Hsum_high].
    exact Hsum_low.
  - dump_pre_spatial.
    rewrite H4, H5, H6.
    unfold fibfib_step_int_range in H9.
    specialize (H9 i).
    edestruct H9 as [_ Hsum_bounds].
    { lia. }
    destruct Hsum_bounds as [Hsum_low Hsum_high].
    exact Hsum_high.
  - dump_pre_spatial. assumption.
Qed.

(* Return witness 1: loop exit, return c = fibfib(n) *)
Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + assert (i = n_pre + 1) by lia.
      subst i.
      rewrite H6.
      replace (n_pre + 1 - 1) with n_pre by lia.
      reflexivity.
Qed.

(* Return witness 2: n=2, return 1 *)
Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + subst n_pre. rewrite fibfib_2. reflexivity.
Qed.

(* Return witness 3: n=1, return 0 *)
Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + subst n_pre. rewrite fibfib_1. reflexivity.
Qed.

(* Return witness 4: n=0, return 0 *)
Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_63_spec.
    split.
    + lia.
    + subst n_pre. rewrite fibfib_0. reflexivity.
Qed.

