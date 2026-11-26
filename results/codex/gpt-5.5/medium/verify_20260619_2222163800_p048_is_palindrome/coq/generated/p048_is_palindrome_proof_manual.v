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
From SimpleC.EE.CAV.verify_20260619_2222163800_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    assumption.
Qed.

Lemma proof_of_p048_is_palindrome_entail_wit_3 : p048_is_palindrome_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + apply H12; lia.
    + assert (k = i) by lia.
      subst k.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      replace (n - 1 - i) with j by lia.
      assumption.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      simpl.
      split.
      * intros _ k Hk Hhalf.
        match goal with
        | Hlen : Zlength l = n |- _ => rewrite Hlen
        end.
        match goal with
        | Hinv : forall x : Z, 0 <= x < i -> Znth x l 0 = Znth (n - 1 - x) l 0 |- _ =>
            apply Hinv; lia
        end.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      simpl.
      split.
      * discriminate.
      * intros Hpal.
        exfalso.
        apply H11.
        specialize (Hpal i).
        assert (0 <= i < Zlength l) by lia.
        assert (i < Zlength l - 1 - i) by lia.
        specialize (Hpal H13 H14).
        rewrite H1 in Hpal.
        rewrite <- H10 in Hpal.
        exact Hpal.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      simpl.
      split.
      * intros _ k Hk Hhalf.
        lia.
      * intros _. reflexivity.
Qed.
