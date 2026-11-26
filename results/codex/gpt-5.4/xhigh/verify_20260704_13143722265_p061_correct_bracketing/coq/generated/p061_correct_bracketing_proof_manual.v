Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260704_13143722265_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n")) # Int |-> len)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; unfold paren_level_upto; simpl; lia.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix.
      intros k Hk.
      lia.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - assert (Himpossible : False).
    {
      match goal with
      | Hpre : problem_61_pre l,
        Hneq40 : Znth i (app l (cons 0 nil)) 0 <> 40,
        Hneq41 : Znth i (app l (cons 0 nil)) 0 <> 41,
        Hile0 : 0 <= i,
        Hilt : i < len,
        Hzlen : Zlength l = len |- _ =>
          unfold problem_61_pre in Hpre;
          assert (Hin : In (Znth i l 0) l) by
            (unfold Znth;
             apply nth_In;
             replace (length l) with (Z.to_nat (Zlength l));
             [apply Z2Nat.inj_lt; lia
             |rewrite Zlength_correct; rewrite Nat2Z.id; reflexivity]);
          apply Forall_forall with (x := Znth i l 0) in Hpre;
          [rewrite app_Znth1 in Hneq40 by lia;
           rewrite app_Znth1 in Hneq41 by lia;
           destruct Hpre as [Heq40 | Heq41];
           lia
          |exact Hin]
      end.
    }
    split_pures.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
    + dump_pre_spatial; contradiction.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hchar : Znth i l 0 = 41).
  {
    match goal with
    | Hchar : Znth i (app l (cons 0 nil)) 0 = 41 |- _ =>
        rewrite app_Znth1 in Hchar by lia;
        exact Hchar
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l = level - 1).
  {
    match goal with
    | Hlevel : level = paren_level_upto i l |- _ =>
        unfold paren_level_upto in Hlevel;
        unfold paren_level_upto;
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
        simpl;
        replace (Z.of_nat (Z.to_nat i)) with i by lia;
        rewrite <- Hlevel;
        unfold paren_delta;
        rewrite Hchar;
        simpl;
        lia
    end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; symmetry; exact Hstep.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * match goal with
        | Hprefix : paren_nonnegative_prefix i l |- _ =>
            unfold paren_nonnegative_prefix in Hprefix;
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite Hstep.
        lia.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hchar : Znth i l 0 = 40).
  {
    match goal with
    | Hchar : Znth i (app l (cons 0 nil)) 0 = 40 |- _ =>
        rewrite app_Znth1 in Hchar by lia;
        exact Hchar
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l = level + 1).
  {
    match goal with
    | Hlevel : level = paren_level_upto i l |- _ =>
        unfold paren_level_upto in Hlevel;
        unfold paren_level_upto;
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
        simpl;
        replace (Z.of_nat (Z.to_nat i)) with i by lia;
        rewrite <- Hlevel;
        unfold paren_delta;
        rewrite Hchar;
        simpl;
        lia
    end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; symmetry; exact Hstep.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * match goal with
        | Hprefix : paren_nonnegative_prefix i l |- _ =>
            unfold paren_nonnegative_prefix in Hprefix;
            apply Hprefix; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite Hstep.
        lia.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_61_spec, paren_balanced.
      simpl.
      split; [intros Htrue | intros _; reflexivity].
      split.
      * match goal with
        | Hlevel0 : level = 0,
          Hlevel : level = paren_level_upto i l,
          Hzlen : Zlength l = len |- _ =>
            assert (Hi : i = Zlength l) by lia;
            rewrite <- Hi;
            rewrite <- Hlevel;
            exact Hlevel0
        end.
      * match goal with
        | Hprefix : paren_nonnegative_prefix i l,
          Hzlen : Zlength l = len |- _ =>
            assert (Hi : i = Zlength l) by lia;
            rewrite <- Hi;
            exact Hprefix
        end.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_61_spec, paren_balanced.
      simpl.
      split; [intro Hfalse; inversion Hfalse | intros [Hbalanced _] ].
      exfalso.
      match goal with
      | Hneq : level <> 0,
        Hlevel : level = paren_level_upto i l,
        Hzlen : Zlength l = len |- _ =>
          assert (Hi : i = Zlength l) by lia;
          apply Hneq;
          rewrite Hlevel;
          rewrite Hi;
          exact Hbalanced
      end.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hchar : Znth i l 0 = 41).
  {
    match goal with
    | Hchar : Znth i (app l (cons 0 nil)) 0 = 41 |- _ =>
        rewrite app_Znth1 in Hchar by lia;
        exact Hchar
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l = level - 1).
  {
    match goal with
    | Hlevel : level = paren_level_upto i l |- _ =>
        unfold paren_level_upto in Hlevel;
        unfold paren_level_upto;
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
        simpl;
        replace (Z.of_nat (Z.to_nat i)) with i by lia;
        rewrite <- Hlevel;
        unfold paren_delta;
        rewrite Hchar;
        simpl;
        lia
    end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_61_spec, paren_balanced.
      simpl.
      split; [intro Hfalse; inversion Hfalse | intros [_ Hprefix_all] ].
      exfalso.
      unfold paren_nonnegative_prefix in Hprefix_all.
      specialize (Hprefix_all i).
      assert (Hrange : 0 <= i < Zlength l) by lia.
      specialize (Hprefix_all Hrange).
      rewrite Hstep in Hprefix_all.
      lia.
Qed.
