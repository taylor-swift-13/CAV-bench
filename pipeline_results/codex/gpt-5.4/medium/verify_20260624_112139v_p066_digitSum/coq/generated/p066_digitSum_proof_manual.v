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
From SimpleC.EE.CAV.verify_20260624_112139v_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  subst ret.
  assert (Hrange : forall j : Z, 0 <= j -> 0 <= Znth j u 0 <= 90).
  {
    intros j Hj.
    destruct (Z_lt_ge_dec j i) as [Hlt | Hge].
    - specialize (H9 j).
      assert (Hji : 0 <= j < i) by lia.
      specialize (H9 Hji).
      destruct H9 as [[[H65 H90] Hu] | [[Hlt65 | Hgt90] Hu]];
      subst;
      lia.
    - rewrite Zlength_correct in H8.
      unfold Znth.
      rewrite nth_overflow by lia.
      lia.
  }
  assert (Hsum : 0 <= sum u <= Z.of_nat (length u) * 90).
  {
    apply sum_bound.
    exact Hrange.
  }
  rewrite Zlength_correct in H8.
  entailer!.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  Exists (@nil Z).
  entailer!.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app u_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  entailer!.
  - rewrite sum_app. simpl. lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + match goal with
      | Hrel : forall k : Z, 0 <= k < i -> _ |- _ =>
          specialize (Hrel k);
          assert (Hki : 0 <= k < i) by lia;
          specialize (Hrel Hki);
          destruct Hrel as [[Hup Hu] | [Hout Hu]]
      end.
      * left. split; [exact Hup |].
        rewrite app_Znth1 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
        exact Hu.
      * right. split; [exact Hout |].
        rewrite app_Znth1 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
        exact Hu.
    + assert (k = i) by lia. subst k.
      assert (Hcur : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { rewrite app_Znth1 by (rewrite H5; lia). reflexivity. }
      left. split; [rewrite <- Hcur; lia |].
      rewrite app_Znth2 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
      simpl. replace (i - Zlength u_2) with 0 by lia. exact Hcur.
  - rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app u_2 (cons 0 nil)).
  entailer!.
  - rewrite sum_app. simpl. lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + match goal with
      | Hrel : forall k : Z, 0 <= k < i -> _ |- _ =>
          specialize (Hrel k);
          assert (Hki : 0 <= k < i) by lia;
          specialize (Hrel Hki);
          destruct Hrel as [[Hup Hu] | [Hout Hu]]
      end.
      * left. split; [exact Hup |].
        rewrite app_Znth1 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
        exact Hu.
      * right. split; [exact Hout |].
        rewrite app_Znth1 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
        exact Hu.
    + assert (k = i) by lia. subst k.
      assert (Hcur : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { rewrite app_Znth1 by (rewrite H5; lia). reflexivity. }
      right. split; [rewrite <- Hcur; lia |].
      rewrite app_Znth2 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
      simpl. replace (i - Zlength u_2) with 0 by lia. reflexivity.
  - rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  Exists (app u_2 (cons 0 nil)).
  entailer!.
  - rewrite sum_app. simpl. lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + match goal with
      | Hrel : forall k : Z, 0 <= k < i -> _ |- _ =>
          specialize (Hrel k);
          assert (Hki : 0 <= k < i) by lia;
          specialize (Hrel Hki);
          destruct Hrel as [[Hup Hu] | [Hout Hu]]
      end.
      * left. split; [exact Hup |].
        rewrite app_Znth1 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
        exact Hu.
      * right. split; [exact Hout |].
        rewrite app_Znth1 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
        exact Hu.
    + assert (k = i) by lia. subst k.
      assert (Hcur : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
      { rewrite app_Znth1 by (rewrite H5; lia). reflexivity. }
      right. split; [rewrite <- Hcur; lia |].
      rewrite app_Znth2 by (match goal with Hlen : Zlength u_2 = i |- _ => rewrite Hlen; lia end).
      simpl. replace (i - Zlength u_2) with 0 by lia. reflexivity.
  - rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  Exists u_2.
  entailer!.
  intros k Hk.
  apply H7.
  lia.
Qed.
