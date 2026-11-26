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
From SimpleC.EE.CAV.verify_20260615_14262723239_p048_is_palindrome Require Import p048_is_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p048_is_palindrome.
Local Open Scope sac.

Lemma proof_of_p048_is_palindrome_entail_wit_2 : p048_is_palindrome_entail_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength; Intros.
  match goal with
  | Hlen0 : Zlength (app l (cons 0 nil)) = n + 1 |- _ =>
      assert (Hlen : Zlength l = n) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen0; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [Heq | Hneq].
      * subst k.
        rewrite app_Znth1 in H by (rewrite Hlen; lia).
        rewrite H6 in H.
        rewrite app_Znth1 in H by (rewrite Hlen; lia).
        exact H.
      * apply H8. lia.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength; Intros.
  match goal with
  | Hlen0 : Zlength (app l (cons 0 nil)) = n + 1 |- _ =>
      assert (Hlen : Zlength l = n) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen0; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + unfold problem_48_spec, bool_of, palindrome.
      dump_pre_spatial.
      split.
      * intros _ k Hk Hmid.
        rewrite Hlen.
        apply H7.
        lia.
      * intros _.
        reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength; Intros.
  match goal with
  | Hlen0 : Zlength (app l (cons 0 nil)) = n + 1 |- _ =>
      assert (Hlen : Zlength l = n) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen0; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H7.
    + unfold problem_48_spec, bool_of, palindrome.
      dump_pre_spatial.
      split.
      * discriminate.
      * intros Hpal.
        rewrite Hlen in Hpal.
        assert (Hi : 0 <= i < n) by lia.
        assert (Hij : i < n - 1 - i) by lia.
        specialize (Hpal i Hi Hij).
        assert (Hneq : Znth i l 0 <> Znth (n - 1 - i) l 0).
        { intro Heq.
          apply H.
          rewrite app_Znth1 by (rewrite Hlen; lia).
          rewrite H6.
          rewrite app_Znth1 by (rewrite Hlen; lia).
          exact Heq. }
        contradiction.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + unfold problem_48_spec, bool_of, palindrome.
      dump_pre_spatial.
      split.
      * intros _ k Hk Hmid.
        lia.
      * intros _.
        reflexivity.
Qed.
