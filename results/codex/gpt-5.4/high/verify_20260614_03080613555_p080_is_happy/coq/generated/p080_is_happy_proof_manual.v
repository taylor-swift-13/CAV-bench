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
From SimpleC.EE.CAV.verify_20260614_03080613555_p080_is_happy Require Import p080_is_happy_goal.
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
  - cancel ((( &( "n" ) )) # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hlen_eq : Zlength l = len |- _ => exact Hlen_eq
      end.
    + dump_pre_spatial.
      match goal with
      | Hascii : ascii_range l |- _ => exact Hascii
      end.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk.
      lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      intro Heq.
      apply H.
      symmetry.
      exact Heq.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hlen_eq : Zlength l = len |- _ => exact Hlen_eq
      end.
    + dump_pre_spatial.
      match goal with
      | Hascii : ascii_range l |- _ => exact Hascii
      end.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hpref : happy_prefix i l |- _ =>
          unfold happy_prefix in Hpref
      end.
      unfold happy_prefix.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * unfold happy_window_end.
        match goal with
        | Hadj : happy_adjacent i l |- _ =>
            unfold happy_adjacent in Hadj
        end.
        match goal with
        | Hneq1 : Znth i (app l (cons 0 nil)) 0 <> Znth (i - 2) (app l (cons 0 nil)) 0 |- _ =>
            rewrite app_Znth1 in Hneq1 by lia;
            rewrite app_Znth1 in Hneq1 by lia
        | Hneq1 : Znth i (l ++ 0 :: nil) 0 <> Znth (i - 2) (l ++ 0 :: nil) 0 |- _ =>
            rewrite app_Znth1 in Hneq1 by lia;
            rewrite app_Znth1 in Hneq1 by lia
        end.
        match goal with
        | Hneq2 : Znth i (app l (cons 0 nil)) 0 <> Znth (i - 1) (app l (cons 0 nil)) 0 |- _ =>
            rewrite app_Znth1 in Hneq2 by lia;
            rewrite app_Znth1 in Hneq2 by lia
        | Hneq2 : Znth i (l ++ 0 :: nil) 0 <> Znth (i - 1) (l ++ 0 :: nil) 0 |- _ =>
            rewrite app_Znth1 in Hneq2 by lia;
            rewrite app_Znth1 in Hneq2 by lia
        end.
        split.
        -- match goal with
           | Hneq2 : Znth i l 0 <> Znth (i - 1) l 0 |- _ => exact Hneq2
           end.
        -- split.
           ++ match goal with
              | Hneq1 : Znth i l 0 <> Znth (i - 2) l 0 |- _ => exact Hneq1
              end.
           ++ match goal with
              | Hadj : Znth (i - 1) l 0 <> Znth (i - 2) l 0 |- _ => exact Hadj
              end.
      * assert (k < i) by lia.
        match goal with
        | Hpref : forall k, 2 <= k < i -> happy_window_end k l |- _ =>
            apply Hpref; lia
        end.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      rewrite app_Znth1 in H0 by lia.
      rewrite app_Znth1 in H0 by lia.
      exact H0.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      rewrite Z.eqb_refl.
      split.
      * lia.
      * intros k Hk0 Hk2.
        match goal with
        | Hpref : happy_prefix i l |- _ =>
            unfold happy_prefix in Hpref
        end.
        assert (Hi : i = len) by lia.
        subst i.
        assert (Hwin : happy_window_end (k + 2) l).
        {
          match goal with
          | Hpref : forall k0, 2 <= k0 < len -> happy_window_end k0 l |- _ =>
              apply Hpref; lia
          end.
        }
        unfold happy_window_end in Hwin.
        destruct Hwin as [H21 [H20 H10]].
        replace (k + 2 - 1) with (k + 1) in H21 by lia.
        replace (k + 2 - 2) with k in H20 by lia.
        replace (k + 2 - 1) with (k + 1) in H10 by lia.
        replace (k + 2 - 2) with k in H10 by lia.
        split.
        -- intro Heq. apply H10. symmetry. exact Heq.
        -- split.
           ++ intro Heq. apply H20. symmetry. exact Heq.
           ++ intro Heq. apply H21. symmetry. exact Heq.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      simpl.
      assert (Heq02 : Znth i l 0 = Znth (i - 2) l 0) by
        match goal with
        | Hneq : Znth i (app l (cons 0 nil)) 0 = Znth (i - 2) (app l (cons 0 nil)) 0 |- _ =>
            rewrite app_Znth1 in Hneq by lia;
            rewrite app_Znth1 in Hneq by lia;
            exact Hneq
        | Hneq : Znth i (l ++ 0 :: nil) 0 = Znth (i - 2) (l ++ 0 :: nil) 0 |- _ =>
            rewrite app_Znth1 in Hneq by lia;
            rewrite app_Znth1 in Hneq by lia;
            exact Hneq
        end.
      right.
      exists (i - 2).
      split; [lia |].
      split; [lia |].
      right.
      left.
      replace (i - 2 + 2) with i by lia.
      symmetry.
      exact Heq02.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      simpl.
      assert (Heq12 : Znth i l 0 = Znth (i - 1) l 0) by
        match goal with
        | Heq : Znth i (app l (cons 0 nil)) 0 = Znth (i - 1) (app l (cons 0 nil)) 0 |- _ =>
            rewrite app_Znth1 in Heq by lia;
            rewrite app_Znth1 in Heq by lia;
            exact Heq
        | Heq : Znth i (l ++ 0 :: nil) 0 = Znth (i - 1) (l ++ 0 :: nil) 0 |- _ =>
            rewrite app_Znth1 in Heq by lia;
            rewrite app_Znth1 in Heq by lia;
            exact Heq
        end.
      right.
      exists (i - 2).
      split; [lia |].
      split; [lia |].
      right.
      right.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      symmetry.
      exact Heq12.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      simpl.
      assert (Heq01 : Znth 0 l 0 = Znth 1 l 0) by
        match goal with
        | Heq : Znth 0 (app l (cons 0 nil)) 0 = Znth 1 (app l (cons 0 nil)) 0 |- _ =>
            rewrite app_Znth1 in Heq by lia;
            rewrite app_Znth1 in Heq by lia;
            exact Heq
        | Heq : Znth 0 (l ++ 0 :: nil) 0 = Znth 1 (l ++ 0 :: nil) 0 |- _ =>
            rewrite app_Znth1 in Heq by lia;
            rewrite app_Znth1 in Heq by lia;
            exact Heq
        end.
      right.
      exists 0.
      split; [lia |].
      split; [lia |].
      left.
      exact Heq01.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      simpl.
      left.
      lia.
Qed.
