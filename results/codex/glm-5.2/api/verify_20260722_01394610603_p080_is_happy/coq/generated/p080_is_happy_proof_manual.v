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
From SimpleC.EE.CAV.verify_20260722_01394610603_p080_is_happy Require Import p080_is_happy_goal.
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
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k [Hk1 Hk2].
      exfalso. lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (2 - 1) with 1 by lia.
      replace (2 - 2) with 0 by lia.
      symmetry.
      rewrite <- (app_Znth1 0 l (cons 0 nil) 0) by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) 1) by lia.
      assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k [Hk1 Hk2].
      assert (Hkchoice : k < i \/ k = i) by lia.
      destruct Hkchoice as [Hklt | Hkeq].
      * match goal with
        | H : happy_prefix i l |- _ =>
            unfold happy_prefix in H;
            specialize (H k);
            assert (Hcond : 2 <= k /\ k < i) by (split; assumption);
            specialize (H Hcond);
            exact H
        end.
      * subst k.
        unfold happy_window_end.
        repeat split.
        -- rewrite <- (app_Znth1 0 l (cons 0 nil) i) by lia.
           rewrite <- (app_Znth1 0 l (cons 0 nil) (i - 1)) by lia.
           assumption.
        -- rewrite <- (app_Znth1 0 l (cons 0 nil) i) by lia.
           rewrite <- (app_Znth1 0 l (cons 0 nil) (i - 2)) by lia.
           assumption.
        -- match goal with
           | H : happy_adjacent i l |- _ =>
               unfold happy_adjacent in H; exact H
           end.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) i) by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) (i - 1)) by lia.
      assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      split.
      * lia.
      * intros j Hj1 Hj2.
        match goal with
        | H : happy_prefix i l |- _ =>
            unfold happy_prefix in H;
            specialize (H (j + 2));
            assert (Hge2 : 2 <= j + 2) by lia;
            assert (Hj2i : j + 2 < i) by lia;
            specialize (H (conj Hge2 Hj2i));
            unfold happy_window_end in H;
            replace (j + 2 - 1) with (j + 1) in H by lia;
            replace (j + 2 - 2) with j in H by lia;
            destruct H as [Ha [Hb Hc]];
            split; [symmetry; exact Hc | split; [symmetry; exact Hb | symmetry; exact Ha]]
        end.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists (i - 2).
      split; [lia |].
      split; [lia |].
      right.
      left.
      replace (i - 2 + 2) with i by lia.
      symmetry.
      rewrite <- (app_Znth1 0 l (cons 0 nil) i) by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) (i - 2)) by lia.
      assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists (i - 2).
      split; [lia |].
      split; [lia |].
      right.
      right.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      symmetry.
      rewrite <- (app_Znth1 0 l (cons 0 nil) i) by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) (i - 1)) by lia.
      assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists 0.
      split; [lia |].
      split; [lia |].
      left.
      replace (0 + 1) with 1 by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) 0) by lia.
      rewrite <- (app_Znth1 0 l (cons 0 nil) 1) by lia.
      assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      left.
      lia.
Qed.
