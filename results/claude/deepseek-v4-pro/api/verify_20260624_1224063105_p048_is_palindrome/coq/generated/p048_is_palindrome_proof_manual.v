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
From SimpleC.EE.CAV.verify_20260624_1224063105_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hjgt0 : 0 < j) by lia.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + intros k Hk_range.
      assert (Hk_i : k <= i) by lia.
      destruct (Z_lt_le_dec k i).
      * apply H6. lia.
      * assert (Hk_eq_i : k = i) by lia. subst k.
        apply Znth_app1 in H.
        2: { rewrite Hlen. lia. }
        apply Znth_app1 in H.
        2: { rewrite Hlen. assert (j < Zlength l) by (rewrite Hlen; lia). lia. }
        assert (Hj_eq : j = n - 1 - i) by lia.
        rewrite Hj_eq.
        exact H.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold problem_48_spec.
      unfold bool_of.
      split.
      * intros _. clear Hzeq.
        unfold palindrome.
        intros k Hk_range Hk_lt.
        assert (Hk_lt_i : k < i).
        { destruct (Z_lt_le_dec k i); auto.
          exfalso.
          assert (Hk_ge_i : k >= i) by lia.
          assert (Hn1k_le_i : n - 1 - k <= i) by lia.
          destruct (Z_le_lt_eq_dec k i) as [Hlt | Heq].
          - exfalso; lia.
          - subst k.
            lia.
        }
        specialize (H4 k).
        assert (Hk_range' : 0 <= k < n) by lia.
        assert (Hk_lt_i' : 0 <= k /\ k < i) by lia.
        specialize (H4 Hk_lt_i').
        rewrite H4.
        assert (Hj_eq : j = n - 1 - k).
        { lia. }
        f_equal. lia.
      * intros Hpal. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold problem_48_spec.
      unfold bool_of.
      split.
      * intros Hfalse. discriminate Hfalse.
      * intros Hpal.
        unfold palindrome in Hpal.
        assert (Hi_len : 0 <= i < Zlength l).
        { rewrite Hlen. lia. }
        assert (Hj_len : 0 <= j < Zlength l).
        { rewrite Hlen. assert (j = n - 1 - i) by lia. lia. }
        rewrite Znth_app1 in H.
        2: { rewrite Zlength_correct in Hi_len. exact Hi_len. }
        rewrite Znth_app1 in H.
        2: { rewrite Zlength_correct in Hj_len. exact Hj_len. }
        assert (Hi_lt_n1i : i < n - 1 - i).
        { assert (i < j) by lia.
          assert (j = n - 1 - i) by lia.
          lia.
        }
        specialize (Hpal i).
        assert (Hpal_range : 0 <= i < Zlength l).
        { rewrite Hlen. lia. }
        assert (Hpal_lt : i < Zlength l - 1 - i).
        { rewrite Hlen. lia. }
        specialize (Hpal Hpal_range Hpal_lt).
        assert (j = n - 1 - i) by lia.
        rewrite H0 in Hpal.
        rewrite Hpal in H.
        apply H. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      subst n.
      intros k Hk.
      exfalso. lia.
    + dump_pre_spatial.
      subst n.
      unfold problem_48_spec.
      unfold bool_of.
      split.
      * intros _. unfold palindrome.
        intros k Hk_range Hk_lt.
        rewrite Hlen in Hk_range.
        exfalso. lia.
      * intros Hpal. reflexivity.
Qed.
