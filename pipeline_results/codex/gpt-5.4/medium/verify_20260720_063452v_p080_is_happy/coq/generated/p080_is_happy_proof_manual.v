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
From SimpleC.EE.CAV.verify_20260720_063452v_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n") )) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      assert (H0idx : 0 <= 0 < Zlength l) by (rewrite H4; lia).
      assert (H1idx : 0 <= 1 < Zlength l) by (rewrite H4; lia).
      pose proof H as Hplain.
      rewrite app_Znth1 in Hplain by exact H0idx.
      rewrite app_Znth1 in Hplain by exact H1idx.
      exact Hplain.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros j Hj. lia.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros j Hj.
      assert (j < i \/ j = i) as [Hlt|Heq] by lia.
      * apply H7; lia.
      * subst j.
        assert (Hi : 0 <= i < Zlength l) by (rewrite H3; lia).
        assert (Hi1 : 0 <= i - 1 < Zlength l) by (rewrite H3; lia).
        assert (Hi2 : 0 <= i - 2 < Zlength l) by (rewrite H3; lia).
        rewrite app_Znth1 in H by exact Hi.
        rewrite app_Znth1 in H by exact Hi2.
        rewrite app_Znth1 in H0 by exact Hi.
        rewrite app_Znth1 in H0 by exact Hi1.
        repeat split.
        -- exact H0.
        -- exact H.
        -- destruct (Z.eq_dec i 2) as [->|Hineq2].
           ++ intro Heq; apply H4; symmetry; exact Heq.
           ++ specialize (H7 (i - 1)).
              assert (2 <= i - 1 < i) by lia.
              specialize (H7 H8).
              destruct H7 as [[Hprev _] _].
              replace (i - 1 - 1) with (i - 2) in Hprev by lia.
              exact Hprev.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros _.
      split.
      * lia.
      * intros i Hi.
        match goal with
        | Hinv : forall j : Z, 2 <= j < i_3 -> _ |- _ =>
            apply Hinv; lia
        end.
    + dump_pre_spatial. intros _. lia.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros Hfalse. lia.
    + dump_pre_spatial.
      intros [Hlen Hforall].
      specialize (Hforall i_3).
      assert (Hi_range : 2 <= i_3 /\ i_3 < len) by lia.
      specialize (Hforall Hi_range).
      assert (Hi : 0 <= i_3 < Zlength l).
      { match goal with
        | Heq : Zlength l = len |- _ => rewrite Heq; lia
        end. }
      assert (Hi2 : 0 <= i_3 - 2 < Zlength l).
      { match goal with
        | Heq : Zlength l = len |- _ => rewrite Heq; lia
        end. }
      assert (Hplain : Znth i_3 l 0 = Znth (i_3 - 2) l 0).
      { pose proof H as Hplain0.
        rewrite app_Znth1 in Hplain0 by exact Hi.
        rewrite app_Znth1 in Hplain0 by exact Hi2.
        exact Hplain0. }
      destruct Hforall as [[_ Hneq] _].
      exfalso.
      apply Hneq.
      exact Hplain.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros Hfalse. lia.
    + dump_pre_spatial.
      intros [Hlen Hforall].
      specialize (Hforall i_3).
      assert (Hi_range : 2 <= i_3 /\ i_3 < len) by lia.
      specialize (Hforall Hi_range).
      assert (Hi : 0 <= i_3 < Zlength l).
      { match goal with
        | Heq : Zlength l = len |- _ => rewrite Heq; lia
        end. }
      assert (Hi1 : 0 <= i_3 - 1 < Zlength l).
      { match goal with
        | Heq : Zlength l = len |- _ => rewrite Heq; lia
        end. }
      assert (Hplain : Znth i_3 l 0 = Znth (i_3 - 1) l 0).
      { pose proof H as Hplain0.
        rewrite app_Znth1 in Hplain0 by exact Hi.
        rewrite app_Znth1 in Hplain0 by exact Hi1.
        exact Hplain0. }
      destruct Hforall as [[Hneq _] _].
      exfalso.
      apply Hneq.
      exact Hplain.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros Hfalse. lia.
    + dump_pre_spatial.
      intros [Hlen Hforall].
      specialize (Hforall 2).
      assert (Hrange2 : 2 <= 2 /\ 2 < len) by lia.
      specialize (Hforall Hrange2).
      assert (H0idx : 0 <= 0 < Zlength l).
      { match goal with
        | Heq : Zlength l = len |- _ => rewrite Heq; lia
        end. }
      assert (H1idx : 0 <= 1 < Zlength l).
      { match goal with
        | Heq : Zlength l = len |- _ => rewrite Heq; lia
        end. }
      assert (Hplain : Znth 0 l 0 = Znth 1 l 0).
      { pose proof H as Hplain0.
        rewrite app_Znth1 in Hplain0 by exact H0idx.
        rewrite app_Znth1 in Hplain0 by exact H1idx.
        exact Hplain0. }
      destruct Hforall as [[_ _] Hneq].
      exfalso.
      apply Hneq.
      symmetry; exact Hplain.
Qed.
