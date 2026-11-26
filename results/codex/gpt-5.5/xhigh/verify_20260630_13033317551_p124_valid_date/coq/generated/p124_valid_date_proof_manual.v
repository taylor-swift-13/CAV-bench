Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Import ListNotations.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260630_13033317551_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p124_valid_date.
From SimpleC.EE.CAV.verify_20260630_13033317551_p124_valid_date Require Import p124_valid_date_lib.
Local Open Scope sac.
Lemma proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold date_format, is_digit in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end;
    repeat rewrite app_Znth1 by lia;
    lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  match goal with
  | H : 10 = len |- _ => rewrite H in *
  end.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int |-> len).
    cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; unfold date_prefix_valid; intros; lia.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Proof.
  pre_process.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H8.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < 5 \/ k = 5) as [Hlt | Heq] by lia.
      * match goal with
        | Hpref : forall k : Z, 0 <= k < 5 -> date_char_valid k l |- _ =>
            apply Hpref; lia
        end.
      * subst k.
        unfold date_char_valid.
        replace (Z.eqb 5 2) with false by reflexivity.
        replace (Z.eqb 5 5) with true by reflexivity.
        simpl.
        match goal with
        | Hread : Znth 5 (app l (cons 0 nil)) 0 = 45 |- _ =>
            rewrite app_Znth1 in Hread by lia; exact Hread
        end.
    + dump_pre_spatial; exact H10.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Proof.
  pre_process.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; match goal with H : len = 10 |- _ => exact H end.
    + dump_pre_spatial; match goal with H : Zlength l = len |- _ => exact H end.
    + dump_pre_spatial; match goal with H : ascii_range l |- _ => exact H end.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < 2 \/ k = 2) as [Hlt | Heq] by lia.
      * match goal with
        | Hpref : forall k : Z, 0 <= k < 2 -> date_char_valid k l |- _ =>
            apply Hpref; lia
        end.
      * subst k.
        unfold date_char_valid.
        replace (Z.eqb 2 2) with true by reflexivity.
        simpl.
        match goal with
        | Hread : Znth 2 (app l (cons 0 nil)) 0 = 45 |- _ =>
            rewrite app_Znth1 in Hread by lia; exact Hread
        end.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; match goal with H : len = 10 |- _ => exact H end.
    + dump_pre_spatial; match goal with H : Zlength l = len |- _ => exact H end.
    + dump_pre_spatial; match goal with H : ascii_range l |- _ => exact H end.
    + dump_pre_spatial.
      unfold date_prefix_valid in *.
      intros k Hk.
      assert (k < i \/ k = i) as [Hlt | Heq] by lia.
      * match goal with
        | Hpref : forall k : Z, 0 <= k < i -> date_char_valid k l |- _ =>
            apply Hpref; lia
        end.
      * subst k.
        unfold date_char_valid.
        replace (Z.eqb i 2) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (Z.eqb i 5) with false by (symmetry; apply Z.eqb_neq; lia).
        simpl.
        unfold is_digit.
        match goal with
        | Hle : Znth i (app l (cons 0 nil)) 0 <= 57,
          Hge : Znth i (app l (cons 0 nil)) 0 >= 48 |- _ =>
            rewrite app_Znth1 in Hle by lia;
            rewrite app_Znth1 in Hge by lia;
            lia
        end.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_3 : p124_valid_date_entail_wit_3.
Proof.
  pre_process.
  assert (i = 10) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; match goal with H : len = 10 |- _ => exact H end.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; match goal with H : Zlength l = len |- _ => exact H end.
    + dump_pre_spatial; match goal with H : ascii_range l |- _ => exact H end.
    + dump_pre_spatial; match goal with H : date_prefix_valid 10 l |- _ => exact H end.
    + dump_pre_spatial.
      match goal with
      | Hlen : len = 10, HZlen : Zlength l = len,
        Hpref : date_prefix_valid 10 l |- _ =>
          unfold date_format;
          repeat split;
          try (rewrite HZlen; rewrite Hlen; reflexivity);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 0 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 1 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 2 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 3 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 4 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 5 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 6 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 7 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 8 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc);
          try (let Hc := fresh "Hc" in
               pose proof (Hpref 9 ltac:(lia)) as Hc;
               unfold date_char_valid in Hc; simpl in Hc; exact Hc)
      end;
      match goal with
      | Hpref : date_prefix_valid 10 l |- 48 <= Znth ?j l 0 =>
          let Hc := fresh "Hc" in
          pose proof (Hpref j ltac:(lia)) as Hc;
          unfold date_char_valid in Hc; simpl in Hc; unfold is_digit in Hc; lia
      | Hpref : date_prefix_valid 10 l |- Znth ?j l 0 <= 57 =>
          let Hc := fresh "Hc" in
          pose proof (Hpref j ltac:(lia)) as Hc;
          unfold date_char_valid in Hc; simpl in Hc; unfold is_digit in Hc; lia
      end.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_4 : p124_valid_date_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; unfold month; repeat rewrite app_Znth1 by lia; reflexivity.
    + dump_pre_spatial; unfold day; repeat rewrite app_Znth1 by lia; reflexivity.
    + dump_pre_spatial; match goal with H : len = 10 |- _ => exact H end.
    + dump_pre_spatial; match goal with H : i = 10 |- _ => exact H end.
    + dump_pre_spatial; match goal with H : Zlength l = len |- _ => exact H end.
    + dump_pre_spatial; match goal with H : ascii_range l |- _ => exact H end.
    + dump_pre_spatial; match goal with H : date_prefix_valid 10 l |- _ => exact H end.
    + dump_pre_spatial; match goal with H : date_format l |- _ => exact H end.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
Qed.

Lemma proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_one_from_bounds; eauto; try lia.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_2 : p124_valid_date_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_one_from_bounds; eauto; try lia.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_3 : p124_valid_date_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_one_from_bounds; eauto; try lia.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_4 : p124_valid_date_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_5 : p124_valid_date_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_6 : p124_valid_date_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_7 : p124_valid_date_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_8 : p124_valid_date_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_9 : p124_valid_date_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_10 : p124_valid_date_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; left; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_11 : p124_valid_date_return_wit_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; right; right.
      unfold days_in_month.
      repeat match goal with
      | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); subst; simpl; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_12 : p124_valid_date_return_wit_12.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      left; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_13 : p124_valid_date_return_wit_13.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_invalid_bounds; try eassumption.
      right; left; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_14 : p124_valid_date_return_wit_14.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_not_date_format; eauto.
      intro Hfmt.
      match goal with
      | Hbad : Znth i (app l (cons 0 nil)) 0 < 48 |- _ =>
          rewrite app_Znth1 in Hbad by lia
      end.
      unfold date_format, is_digit in Hfmt.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      assert (i = 0 \/ i = 1 \/ i = 3 \/ i = 4 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
      repeat match goal with
      | H : _ \/ _ |- _ => destruct H as [H | H]; subst; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_15 : p124_valid_date_return_wit_15.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_not_date_format; eauto.
      intro Hfmt.
      match goal with
      | Hbad : Znth i (app l (cons 0 nil)) 0 > 57 |- _ =>
          rewrite app_Znth1 in Hbad by lia
      end.
      unfold date_format, is_digit in Hfmt.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      assert (i = 0 \/ i = 1 \/ i = 3 \/ i = 4 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
      repeat match goal with
      | H : _ \/ _ |- _ => destruct H as [H | H]; subst; try lia
      end; lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_16 : p124_valid_date_return_wit_16.
Proof.
  pre_process.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_not_date_format; eauto.
      intro Hfmt.
      match goal with
      | Hbad : Znth 5 (app l (cons 0 nil)) 0 <> 45 |- _ =>
          rewrite app_Znth1 in Hbad by lia
      end.
      unfold date_format in Hfmt.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_17 : p124_valid_date_return_wit_17.
Proof.
  pre_process.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_not_date_format; eauto.
      intro Hfmt.
      match goal with
      | Hbad : Znth 2 (app l (cons 0 nil)) 0 <> 45 |- _ =>
          rewrite app_Znth1 in Hbad by lia
      end.
      unfold date_format in Hfmt.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      lia.
Qed.

Lemma proof_of_p124_valid_date_return_wit_18 : p124_valid_date_return_wit_18.
Proof.
  pre_process.
  subst retval.
  match goal with
  | H : len <> 10 |- _ => idtac
  end.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      eapply p124_problem_spec_zero_from_not_date_format; eauto.
      intro Hfmt.
      unfold date_format in Hfmt.
      destruct Hfmt as [Hfmt_len _].
      lia.
Qed.
