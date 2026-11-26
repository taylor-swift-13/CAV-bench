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
From SimpleC.EE.CAV.verify_20260626_05331031826_p139_special_factorial Require Import p139_special_factorial_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p139_special_factorial.
Local Open Scope sac.

(* Helper lemmas *)

Lemma factorial_step : forall i, 1 <= i -> factorial (i-1) * i = factorial i.
Proof.
  intros i Hi. unfold factorial.
  destruct (Z_lt_le_dec 1 i) as [Hgt | Hle].
  - assert (Hnat: Z.to_nat i = S (Z.to_nat (i - 1))).
    { assert (Hi' : i = (i - 1) + 1) by lia.
      rewrite Hi'. rewrite Z2Nat.inj_add by lia. simpl. lia. }
    rewrite Hnat. simpl.
    replace (Z.leb i 1) with false by (symmetry; apply Z.leb_nle; lia).
    simpl. ring.
  - assert (i = 1) by lia. subst. simpl. reflexivity.
Qed.

Lemma bfact_coq_step : forall i, 1 <= i -> bfact_coq (i-1) * factorial i = bfact_coq i.
Proof.
  intros i Hi. unfold bfact_coq.
  assert (Hnat: Z.to_nat i = S (Z.to_nat (i - 1))).
  { assert (Hi' : i = (i - 1) + 1) by lia.
    rewrite Hi'. rewrite Z2Nat.inj_add by lia. simpl. lia. }
  rewrite Hnat. simpl.
  replace (Z.leb i 0) with false by (symmetry; apply Z.leb_nle; lia).
  simpl. unfold factorial. fold factorial. ring.
Qed.

Ltac compute_factorial := unfold factorial; simpl; lia.
Ltac compute_bfact := unfold bfact_coq; simpl; lia.

Lemma factorial_bound : forall n, 0 <= n <= 7 -> 1 <= factorial n <= 5040.
Proof.
  intros n [Hlo Hhi].
  destruct (Z.eq_dec n 0); [subst; compute_factorial |].
  destruct (Z.eq_dec n 1); [subst; compute_factorial |].
  destruct (Z.eq_dec n 2); [subst; compute_factorial |].
  destruct (Z.eq_dec n 3); [subst; compute_factorial |].
  destruct (Z.eq_dec n 4); [subst; compute_factorial |].
  destruct (Z.eq_dec n 5); [subst; compute_factorial |].
  destruct (Z.eq_dec n 6); [subst; compute_factorial |].
  destruct (Z.eq_dec n 7); [subst; compute_factorial |].
  exfalso. lia.
Qed.

Lemma bfact_coq_bound : forall n, 0 <= n <= 7 -> 1 <= bfact_coq n <= 125411328000.
Proof.
  intros n [Hlo Hhi].
  destruct (Z.eq_dec n 0); [subst; compute_bfact |].
  destruct (Z.eq_dec n 1); [subst; compute_bfact |].
  destruct (Z.eq_dec n 2); [subst; compute_bfact |].
  destruct (Z.eq_dec n 3); [subst; compute_bfact |].
  destruct (Z.eq_dec n 4); [subst; compute_bfact |].
  destruct (Z.eq_dec n 5); [subst; compute_bfact |].
  destruct (Z.eq_dec n 6); [subst; compute_bfact |].
  destruct (Z.eq_dec n 7); [subst; compute_bfact |].
  exfalso. lia.
Qed.

(* Witness proofs *)

Lemma proof_of_p139_special_factorial_safety_wit_4 : p139_special_factorial_safety_wit_4.
Proof.
  pre_process. entailer!.
  - subst fact.
    assert (0 <= i - 1 <= 7) as Hrange by lia.
    pose proof (factorial_bound _ Hrange) as [Hlo Hhi].
    nia.
  - subst fact.
    assert (0 <= i - 1 <= 7) as Hrange by lia.
    pose proof (factorial_bound _ Hrange) as [Hlo Hhi].
    nia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process. entailer!.
  - subst bfact fact.
    assert (0 <= i - 1 <= 7) as Hrange by lia.
    pose proof (bfact_coq_bound _ Hrange) as [Hblo Hbhi].
    pose proof (factorial_bound _ Hrange) as [Hflo Hfhi].
    assert (factorial (i - 1) * i <= 40320) by nia.
    nia.
  - subst bfact fact.
    assert (0 <= i - 1 <= 7) as Hrange by lia.
    pose proof (bfact_coq_bound _ Hrange) as [Hblo Hbhi].
    pose proof (factorial_bound _ Hrange) as [Hflo Hfhi].
    assert (factorial (i - 1) * i <= 40320) by nia.
    nia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process. entailer!.
  - subst bfact fact.
    replace (i + 1 - 1) with i by lia.
    rewrite (factorial_step i) by lia.
    apply bfact_coq_step. lia.
  - subst fact.
    replace (i + 1 - 1) with i by lia.
    apply factorial_step. lia.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process. entailer!.
  unfold problem_139_spec.
  subst bfact.
  assert (i = n_pre + 1) by lia.
  subst i.
  replace (n_pre + 1 - 1) with n_pre by lia.
  reflexivity.
Qed.
