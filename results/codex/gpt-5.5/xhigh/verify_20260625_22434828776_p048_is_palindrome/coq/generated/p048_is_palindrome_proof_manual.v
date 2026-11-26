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
From SimpleC.EE.CAV.verify_20260625_22434828776_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
  subst j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; auto.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hki | Hki].
    + match goal with
      | Hinv : forall k0 : Z, 0 <= k0 < i ->
          Znth k0 l 0 = Znth (n - 1 - k0) l 0 |- _ =>
          apply Hinv; lia
      end.
    + assert (k = i) by lia.
      subst k.
      match goal with
      | Hlen : Zlength l = n,
        Heq : Znth i (l ++ 0 :: nil) 0 =
              Znth (n - 1 - i) (l ++ 0 :: nil) 0 |- _ =>
          rewrite !app_Znth1 in Heq by (rewrite Hlen; lia);
          exact Heq
      end.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  subst j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold problem_48_spec, bool_of, palindrome.
    split.
    + intros _ k Hk Hhalf.
      assert (k < i) by lia.
      rewrite H2.
      apply H10; lia.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  subst j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold problem_48_spec, bool_of, palindrome.
    split.
    + intros Hfalse.
      discriminate Hfalse.
    + intros Hpal.
      exfalso.
      match goal with
      | Hneq : Znth i (l ++ 0 :: nil) 0 <>
                 Znth (n - 1 - i) (l ++ 0 :: nil) 0,
        Hlen : Zlength l = n |- _ =>
          apply Hneq;
          rewrite !app_Znth1 by (rewrite Hlen; lia);
          rewrite <- Hlen;
          apply Hpal; lia
      end.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold problem_48_spec, bool_of, palindrome.
    split.
    + intros _ k Hk _.
      lia.
    + intros _.
      reflexivity.
Qed.
