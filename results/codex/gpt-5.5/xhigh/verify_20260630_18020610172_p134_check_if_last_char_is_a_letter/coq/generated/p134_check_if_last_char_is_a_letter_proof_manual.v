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
From SimpleC.EE.CAV.verify_20260630_18020610172_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p134_check_if_last_char_is_a_letter.
Local Open Scope sac.

Lemma proof_of_p134_check_if_last_char_is_a_letter_entail_wit_1_1 : p134_check_if_last_char_is_a_letter_entail_wit_1_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite app_Znth1 by lia.
      reflexivity.
    + unfold is_alpha.
      right.
      rewrite <- (app_Znth1 0 l (0 :: nil) (len - 1)) by lia.
      lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_entail_wit_1_2 : p134_check_if_last_char_is_a_letter_entail_wit_1_2.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite app_Znth1 by lia.
      reflexivity.
    + unfold is_alpha.
      left.
      rewrite <- (app_Znth1 0 l (0 :: nil) (len - 1)) by lia.
      lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 : p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_134_spec, bool_of.
    simpl.
    split; intro Hspec.
    + discriminate Hspec.
    + unfold ends_with_single_letter in Hspec.
      destruct Hspec as [_ [_ [Hsingle | Hprev]]].
      * lia.
      * rewrite H3 in Hprev.
        rewrite app_Znth1 in H by lia.
        congruence.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_134_spec, bool_of.
    simpl.
    split; intro Hbool.
    + unfold ends_with_single_letter.
      repeat split.
      * rewrite H3; lia.
      * rewrite H3.
        exact H6.
      * right.
        rewrite H3.
        rewrite <- (app_Znth1 0 l (0 :: nil) (len - 2)) by lia.
        exact H.
    + reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_134_spec, bool_of.
    simpl.
    split; intro Hbool.
    + unfold ends_with_single_letter.
      repeat split.
      * rewrite H2; lia.
      * rewrite H2.
        exact H5.
      * left.
        rewrite H2.
        exact H.
    + reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_134_spec, bool_of.
    simpl.
    split; intro Hspec.
    + discriminate Hspec.
    + unfold ends_with_single_letter in Hspec.
      destruct Hspec as [_ [Halpha _]].
      assert (Hlast : Znth (len - 1) (l ++ 0 :: nil) 0 = Znth (len - 1) l 0).
      {
        rewrite app_Znth1 by lia.
        reflexivity.
      }
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite Hlen in Halpha
      end.
      rewrite <- Hlast in Halpha.
      unfold is_alpha in Halpha.
      destruct Halpha as [[? ?] | [? ?]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_134_spec, bool_of.
    simpl.
    split; intro Hspec.
    + discriminate Hspec.
    + unfold ends_with_single_letter in Hspec.
      destruct Hspec as [_ [Halpha _]].
      assert (Hlast : Znth (len - 1) (l ++ 0 :: nil) 0 = Znth (len - 1) l 0).
      {
        rewrite app_Znth1 by lia.
        reflexivity.
      }
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite Hlen in Halpha
      end.
      rewrite <- Hlast in Halpha.
      unfold is_alpha in Halpha.
      destruct Halpha as [[? ?] | [? ?]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_134_spec, bool_of.
    simpl.
    split; intro Hspec.
    + discriminate Hspec.
    + unfold ends_with_single_letter in Hspec.
      destruct Hspec as [_ [Halpha _]].
      assert (Hlast : Znth (len - 1) (l ++ 0 :: nil) 0 = Znth (len - 1) l 0).
      {
        rewrite app_Znth1 by lia.
        reflexivity.
      }
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite Hlen in Halpha
      end.
      rewrite <- Hlast in Halpha.
      unfold is_alpha in Halpha.
      destruct Halpha as [[? ?] | [? ?]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  subst retval.
  assert (Hlen0 : len = 0) by lia.
  subst len.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (0 + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial.
    + intros k Hk.
      lia.
    + unfold problem_134_spec, bool_of.
      simpl.
      split; intro Hspec.
      * discriminate Hspec.
      * unfold ends_with_single_letter in Hspec.
        destruct Hspec as [Hnonempty _].
        match goal with
        | H : Zlength l = 0 |- _ => rewrite H in Hnonempty; lia
        end.
Qed.
