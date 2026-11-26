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
From SimpleC.EE.CAV.verify_20260623_22444128799_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (&("n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold happy_prefix. intros k Hk. lia.
    + dump_pre_spatial. unfold happy_adjacent.
      assert (HZ0 : Znth 0 (l ++ (0 :: nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      assert (HZ1 : Znth 1 (l ++ (0 :: nil)) 0 = Znth 1 l 0) by (apply app_Znth1; lia).
      rewrite HZ0, HZ1 in *.
      intro Hc; match goal with H : Znth 0 l 0 <> Znth 1 l 0 |- _ => apply H; symmetry; exact Hc end.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * match goal with
        | H : happy_prefix i l |- _ =>
          assert (2 <= k < i) by lia; apply H; assumption
        end.
      * assert (k = i) by lia. subst k.
        unfold happy_window_end.
        assert (HZi : Znth i (l ++ (0 :: nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
        assert (HZi1 : Znth (i-1) (l ++ (0 :: nil)) 0 = Znth (i-1) l 0) by (apply app_Znth1; lia).
        assert (HZi2 : Znth (i-2) (l ++ (0 :: nil)) 0 = Znth (i-2) l 0) by (apply app_Znth1; lia).
        unfold happy_adjacent in *.
        rewrite HZi in *.
        rewrite HZi1 in *.
        rewrite HZi2 in *.
        repeat split; assumption.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      assert (HZi : Znth i (l ++ (0 :: nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (HZi1 : Znth (i-1) (l ++ (0 :: nil)) 0 = Znth (i-1) l 0) by (apply app_Znth1; lia).
      rewrite HZi in *.
      rewrite HZi1 in *.
      assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec. cbn.
      split.
      * lia.
      * intros j Hj Hj2.
        assert (Hk : 2 <= j + 2 < i) by lia.
        unfold happy_prefix, happy_window_end in *.
        match goal with
        | H : forall k, _ -> _ |- _ =>
          specialize (H (j + 2) Hk);
          destruct H as [Ha [Hc Hd]]
        end.
        replace (j + 2 - 1) with (j + 1) in * by lia.
        replace (j + 2 - 2) with j in * by lia.
        repeat split.
        { exact (fun H => Hd (eq_sym H)). }
        { exact (fun H => Hc (eq_sym H)). }
        { exact (fun H => Ha (eq_sym H)). }
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec. cbn.
      right.
      exists (i - 2).
      split.
      { lia. }
      split.
      { lia. }
      right. left.
      replace (i - 2 + 2) with i by lia.
      assert (HZi : Znth i (l ++ (0 :: nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (HZi2 : Znth (i-2) (l ++ (0 :: nil)) 0 = Znth (i-2) l 0) by (apply app_Znth1; lia).
      symmetry.
      rewrite <- HZi2.
      rewrite <- HZi.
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
      unfold problem_80_spec. cbn.
      right.
      exists (i - 2).
      split.
      { lia. }
      split.
      { lia. }
      right. right.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      assert (HZi : Znth i (l ++ (0 :: nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (HZi1 : Znth (i-1) (l ++ (0 :: nil)) 0 = Znth (i-1) l 0) by (apply app_Znth1; lia).
      symmetry.
      rewrite <- HZi1.
      rewrite <- HZi.
      assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec. cbn.
      right.
      exists 0.
      split.
      { lia. }
      split.
      { lia. }
      left.
      replace (0 + 1) with 1 by lia.
      replace (0 + 2) with 2 by lia.
      assert (HZ0 : Znth 0 (l ++ (0 :: nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      assert (HZ1 : Znth 1 (l ++ (0 :: nil)) 0 = Znth 1 l 0) by (apply app_Znth1; lia).
      rewrite <- HZ0.
      rewrite <- HZ1.
      assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec. cbn.
      left.
      lia.
Qed.
