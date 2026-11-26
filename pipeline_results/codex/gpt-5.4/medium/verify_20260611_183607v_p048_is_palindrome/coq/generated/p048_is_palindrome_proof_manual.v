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
From SimpleC.EE.CAV.verify_20260611_183607v_p048_is_palindrome Require Import p048_is_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p048_is_palindrome_entail_wit_1 : p048_is_palindrome_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p048_is_palindrome_entail_wit_2 : p048_is_palindrome_entail_wit_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre).
  Intros_p Hlen.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
  assert (Hl : Zlength l = n) by lia.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [Heq | Hneq].
      * subst k.
        assert (Hj : j = n - 1 - i) by lia.
        rewrite app_Znth1 in H by (rewrite Hl; lia).
        rewrite app_Znth1 in H by (rewrite Hl; lia).
        rewrite Hj in H.
        exact H.
      * apply H5; lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k j) as [Heq | Hneq].
      * subst k.
        assert (Hi' : i = n - 1 - j) by lia.
        rewrite app_Znth1 in H by (rewrite Hl; lia).
        rewrite app_Znth1 in H by (rewrite Hl; lia).
        rewrite Hi' in H.
        symmetry; exact H.
      * apply H6; lia.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre).
  Intros_p Hlen.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
  assert (Hl : Zlength l = n) by lia.
  left.
  exists i.
  hnf.
  split.
  - hnf.
    split.
    + hnf.
      split.
      * hnf. easy.
      * hnf. apply Z.compare_lt_iff; lia.
    + hnf.
      assert (Hj : j = n - 1 - i) by lia.
      rewrite app_Znth1 in H by (rewrite Hl; lia).
      rewrite app_Znth1 in H by (rewrite Hl; lia).
      rewrite Hj in H.
      exact H.
  - exact H7.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  subst retval n.
  right.
  hnf.
  split.
  { hnf. easy. }
  { hnf.
    split.
    { hnf. intros k Hk. lia. }
    { exact H. } }
Qed.
