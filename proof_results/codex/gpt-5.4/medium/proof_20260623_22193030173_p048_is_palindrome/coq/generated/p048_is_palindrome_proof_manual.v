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
From SimpleC.EE.CAV.proof_20260623_22193030173_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct Hk as [Hk0 Hk1].
      assert (k < i \/ k = i) by lia.
      destruct H13 as [Hlt | Heq].
      * apply H12; lia.
      * subst k.
        replace (n - 1 - i) with j by lia.
        rewrite app_Znth1 in H by (rewrite H3; lia).
        rewrite app_Znth1 in H by (rewrite H3; lia).
        exact H.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + unfold problem_48_spec, bool_of, palindrome.
      split.
      * intros _ k Hk Hmid.
        rewrite H2 in Hk, Hmid.
        replace (Zlength l - 1 - k) with (n - 1 - k) by lia.
        apply H11.
        lia.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + unfold problem_48_spec, bool_of, palindrome.
      split.
      * discriminate.
      * intros Hpal.
        specialize (Hpal i).
        assert (Hi : 0 <= i < Zlength l) by (rewrite H3; lia).
        assert (Hmid : i < Zlength l - 1 - i) by (rewrite H3; lia).
        specialize (Hpal Hi Hmid).
        replace (Zlength l - 1 - i) with j in Hpal by (rewrite H3; lia).
        rewrite app_Znth1 in H by (rewrite H3; lia).
        rewrite app_Znth1 in H by (rewrite H3; lia).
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
      split.
      * intros _ k Hk _.
        rewrite H4 in Hk.
        pose proof Zlength_nonneg l.
        lia.
      * intros _. reflexivity.
Qed.
