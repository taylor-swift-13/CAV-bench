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
From SimpleC.EE.CAV.verify_20260623_03135026572_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
  - split_pures; dump_pre_spatial; try (assumption || lia).
    intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hkne].
    + subst k.
      assert (Hlen : Zlength l = n) by assumption.
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite Hlen; lia).
      assert (Hj_range : 0 <= j < Zlength l) by (rewrite Hlen; lia).
      rewrite app_Znth1 in H by lia;
      rewrite app_Znth1 in H by lia;
      assert (Hji : j = n - 1 - i) by assumption;
      rewrite Hji in H;
      exact H.
    + assert (Hklt : k < i) by lia.
      match goal with
      | Hinv : forall k0, 0 <= k0 < i -> Znth k0 l 0 = Znth (n - 1 - k0) l 0 |- _ =>
          apply (Hinv k (conj (proj1 Hk) Hklt))
      end.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try (assumption || lia).
    unfold problem_48_spec, bool_of.
    split.
    + intros _.
      intros k Hk1 Hk2.
      assert (Hlen : Zlength l = n) by assumption.
      assert (H0k : 0 <= k) by lia.
      assert (Hki : k < i) by (rewrite Hlen in Hk2; lia).
      match goal with
      | Hinv : forall k0, 0 <= k0 < i -> Znth k0 l 0 = Znth (n - 1 - k0) l 0 |- _ =>
          assert (Hk3 : Znth k l 0 = Znth (n - 1 - k) l 0) by exact (Hinv k (conj H0k Hki))
      end.
      rewrite Hlen.
      exact Hk3.
    + intros _. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try (assumption || lia).
    unfold problem_48_spec, bool_of.
    split.
    + intros Hb. discriminate Hb.
    + intros Hp.
      exfalso.
      assert (Hlen : Zlength l = n) by assumption.
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite Hlen; lia).
      assert (Hj_range : 0 <= j < Zlength l) by (rewrite Hlen; lia).
      rewrite app_Znth1 in H by lia;
      rewrite app_Znth1 in H by lia;
      assert (Hji : Zlength l - 1 - i = j) by (rewrite Hlen; lia);
      assert (Hilt : i < Zlength l - 1 - i) by (rewrite Hji; lia);
      specialize (Hp i Hi_range Hilt);
      rewrite Hji in Hp;
      apply H; exact Hp.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try (assumption || lia).
    unfold problem_48_spec, bool_of.
    split.
    + intros _.
      intros k Hk1 Hk2.
      exfalso.
      assert (Hlen : Zlength l = n) by assumption.
      assert (Hn : n = 0) by lia.
      rewrite Hn in Hlen.
      rewrite Hlen in Hk1.
      lia.
    + intros _. reflexivity.
Qed.
