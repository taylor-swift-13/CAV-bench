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
From SimpleC.EE.CAV.verify_20260613_08405727229_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite (app_Znth1 0 l (0 :: nil) j) in H by lia.
      exact H.
    + dump_pre_spatial; exact H9.
    + dump_pre_spatial; exact H10.
Qed.

Lemma proof_of_p048_is_palindrome_entail_wit_3 : p048_is_palindrome_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite (app_Znth1 0 l (0 :: nil) j) in H by lia.
      exact H.
    + dump_pre_spatial; exact H9.
    + dump_pre_spatial; exact H10.
Qed.

Lemma proof_of_p048_is_palindrome_entail_wit_4 : p048_is_palindrome_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H8; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite <- H5.
        exact H6.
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
      * intros _ k Hk Hmid.
        rewrite H1.
        apply H9.
        lia.
      * intros _.
        reflexivity.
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
      * intros Hfalse.
        discriminate.
      * intros Hpal.
        specialize (Hpal i).
        rewrite H1 in Hpal.
        specialize (Hpal ltac:(lia) ltac:(lia)).
        assert (Znth i l 0 <> Znth ((n - 1) - i) l 0) as Hneq.
        { rewrite <- H7. exact H8. }
        exfalso.
        exact (Hneq Hpal).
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
      * intros _ k Hk _.
        exfalso.
        rewrite H4 in Hk.
        lia.
      * intros _.
        reflexivity.
Qed.
