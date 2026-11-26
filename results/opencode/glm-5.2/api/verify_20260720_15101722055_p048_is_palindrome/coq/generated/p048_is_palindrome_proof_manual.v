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
From SimpleC.EE.CAV.verify_20260720_15101722055_p048_is_palindrome Require Import p048_is_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p048_is_palindrome.
Local Open Scope sac.

Lemma proof_of_p048_is_palindrome_entail_wit_2 : p048_is_palindrome_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * match goal with
        | Hinv : forall k0 : Z, _ -> Znth k0 l 0 = _ |- _ => apply (Hinv k); split; lia
        end.
      * assert (k = i) by lia. subst k.
        assert (Hnij : n - 1 - i = j) by lia.
        rewrite Hnij.
        assert (HZi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
        { apply app_Znth1. match goal with Hlen : Zlength l = n |- _ => rewrite Hlen; lia end. }
        assert (HZj : Znth j (app l (cons 0 nil)) 0 = Znth j l 0).
        { apply app_Znth1. match goal with Hlen : Zlength l = n |- _ => rewrite Hlen; lia end. }
        match goal with
        | Heq : Znth i (app l (cons 0 nil)) 0 = Znth j (app l (cons 0 nil)) 0 |- _ =>
          rewrite HZi in Heq; rewrite HZj in Heq; exact Heq
        end.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      split.
      * intros _ k Hk1 Hk2.
        match goal with Hlen : Zlength l = n |- _ => rewrite Hlen in Hk1; rewrite Hlen in Hk2; rewrite Hlen end.
        assert (Hki : 0 <= k < i) by lia.
        match goal with
        | H : forall k0 : Z, _ -> Znth k0 l 0 = _ |- _ => apply (H k); split; lia
        end.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      split.
      * intros Hbool. assert (Hf : Z.eqb 0 1 = false) by (apply Z.eqb_neq; lia).
        rewrite Hf in Hbool. discriminate Hbool.
      * intros Hpal.
        exfalso.
        assert (Hil : 0 <= i < Zlength l) by
          (match goal with Hlen : Zlength l = n |- _ => rewrite Hlen; lia end).
        assert (Hklt : i < Zlength l - 1 - i) by
          (match goal with Hlen : Zlength l = n |- _ => rewrite Hlen; lia end).
        specialize (Hpal i Hil Hklt).
        match goal with Hlen : Zlength l = n |- _ => rewrite Hlen in Hpal end.
        assert (Hnij : n - 1 - i = j) by lia.
        rewrite Hnij in Hpal.
        assert (HZi : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
        { apply app_Znth1. match goal with Hlen : Zlength l = n |- _ => rewrite Hlen; lia end. }
        assert (HZj : Znth j (app l (cons 0 nil)) 0 = Znth j l 0).
        { apply app_Znth1. match goal with Hlen : Zlength l = n |- _ => rewrite Hlen; lia end. }
        match goal with
        | Hneq : Znth i (app l (cons 0 nil)) 0 <> Znth j (app l (cons 0 nil)) 0 |- _ =>
          rewrite HZi in Hneq; rewrite HZj in Hneq; exact (Hneq Hpal)
        end.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      split.
      * intros _ k Hk1 Hk2.
        assert (Hlen0 : Zlength l = 0) by
          (match goal with H : Zlength l = n |- _ => rewrite H; lia end).
        rewrite Hlen0 in Hk1. lia.
      * intros _. reflexivity.
Qed.
