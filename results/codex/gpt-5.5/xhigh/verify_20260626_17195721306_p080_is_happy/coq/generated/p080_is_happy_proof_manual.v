Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260626_17195721306_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      left.
      lia.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  subst retval.
  assert (H01_l : Znth 0 l 0 = Znth 1 l 0).
  {
    match goal with
    | H : Znth 0 (app l (cons 0 nil)) 0 =
          Znth 1 (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in H by lia;
        rewrite app_Znth1 in H by lia;
        exact H
    end.
  }
  Exists 0.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H01_l.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists 0.
      repeat split; try lia.
      left.
      exact H01_l.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_3 : p080_is_happy_entail_wit_3.
Proof.
  pre_process.
  subst retval.
  assert (H01_l : Znth 0 l 0 <> Znth 1 l 0).
  {
    match goal with
    | H : Znth 0 (app l (cons 0 nil)) 0 <>
          Znth 1 (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in H by lia;
        rewrite app_Znth1 in H by lia;
        exact H
    end.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk.
      lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (2 - 1) with 1 by lia.
      replace (2 - 2) with 0 by lia.
      congruence.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_4 : p080_is_happy_entail_wit_4.
Proof.
  pre_process.
  assert (Hfail : Znth (i - 1) l 0 = Znth i l 0).
  {
    match goal with
    | H : Znth i (app l (cons 0 nil)) 0 =
          Znth (i - 1) (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in H by lia;
        rewrite app_Znth1 in H by lia;
        symmetry;
        exact H
    end.
  }
  Exists (i - 2).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      exact Hfail.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists (i - 2).
      repeat split; try lia.
      right.
      right.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      exact Hfail.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_5 : p080_is_happy_entail_wit_5.
Proof.
  pre_process.
  assert (Hfail : Znth (i - 2) l 0 = Znth i l 0).
  {
    match goal with
    | H : Znth i (app l (cons 0 nil)) 0 =
          Znth (i - 2) (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in H by lia;
        rewrite app_Znth1 in H by lia;
        symmetry;
        exact H
    end.
  }
  Exists (i - 2).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      replace (i - 2 + 2) with i by lia.
      exact Hfail.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists (i - 2).
      repeat split; try lia.
      right.
      left.
      replace (i - 2 + 2) with i by lia.
      exact Hfail.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_6 : p080_is_happy_entail_wit_6.
Proof.
  pre_process.
  assert (Hneq_i_i2 : Znth i l 0 <> Znth (i - 2) l 0).
  {
    match goal with
    | H : Znth i (app l (cons 0 nil)) 0 <>
          Znth (i - 2) (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in H by lia;
        rewrite app_Znth1 in H by lia;
        exact H
    end.
  }
  assert (Hneq_i_i1 : Znth i l 0 <> Znth (i - 1) l 0).
  {
    match goal with
    | H : Znth i (app l (cons 0 nil)) 0 <>
          Znth (i - 1) (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in H by lia;
        rewrite app_Znth1 in H by lia;
        exact H
    end.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial.
      unfold happy_prefix in *.
      intros k Hk.
      assert (k < i \/ k = i) as [Hlt | ->] by lia.
      * match goal with
        | H : forall k : Z, 2 <= k < i -> happy_window_end k l |- _ => apply H; lia
        end.
      * unfold happy_window_end.
        repeat split; try assumption.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      exact Hneq_i_i1.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_8 : p080_is_happy_entail_wit_8.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; exact Hi_len.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial; try lia; try assumption; unfold problem_80_pre in *; auto.
    + dump_pre_spatial.
      rewrite <- Hi_len.
      match goal with
      | H : happy_prefix i l |- happy_prefix i l => exact H
      end.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      split.
      * lia.
      * intros j Hj0 Hj2.
        assert (Hwin : happy_window_end (j + 2) l).
        {
          match goal with
          | H : happy_prefix i l |- _ =>
              unfold happy_prefix in H;
              apply H;
              lia
          end.
        }
        unfold happy_window_end in Hwin.
        destruct Hwin as [H2_1 [H2_0 H1_0]].
        replace (j + 2 - 1) with (j + 1) in H2_1 by lia.
        replace (j + 2 - 2) with j in H2_0 by lia.
        replace (j + 2 - 1) with (j + 1) in H1_0 by lia.
        replace (j + 2 - 2) with j in H1_0 by lia.
        repeat split; intro Heq.
        -- apply H1_0; symmetry; exact Heq.
        -- apply H2_0; symmetry; exact Heq.
        -- apply H2_1; symmetry; exact Heq.
Qed.
