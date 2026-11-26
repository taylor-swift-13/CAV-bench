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
From SimpleC.EE.CAV.proof_20260625_16413721876_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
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
  entailer!.
  - unfold is_alpha.
    lia.
  - rewrite app_Znth1 by lia.
    reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_entail_wit_1_2 : p134_check_if_last_char_is_a_letter_entail_wit_1_2.
Proof.
  pre_process.
  subst retval.
  entailer!.
  - unfold is_alpha.
    lia.
  - rewrite app_Znth1 by lia.
    reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 : p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  unfold problem_134_spec, bool_of, ends_with_single_letter.
  entailer!.
  split.
  - intros Hfalse.
    discriminate.
  - intros [Hlen [_ [Hsingle | Hspace]]].
    + exfalso; lia.
    + exfalso.
      rewrite <- H3 in H.
      rewrite app_Znth1 in H by lia.
      congruence.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  unfold problem_134_spec, bool_of, ends_with_single_letter.
  entailer!.
  split.
  - intros _.
    split.
    + lia.
    + split.
      * subst chr.
        replace (Zlength l - 1) with (len - 1) by lia.
        assumption.
      * right.
        replace (Zlength l - 2) with (len - 2) by lia.
        rewrite app_Znth1 in H by lia.
        assumption.
  - intros _.
    reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  subst retval.
  assert (len = 1) by lia.
  subst len.
  unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
  entailer!.
  split.
  - intros _.
    split.
    + lia.
    + split.
      * rewrite H8.
        replace (Znth (1 - 1) l 0) with (Znth (1 - 1) (l ++ 0 :: nil) 0).
        2:{
          rewrite app_Znth1 by lia.
          reflexivity.
        }
        left; lia.
      * left; lia.
  - intros _.
    reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  subst retval.
  assert (len = 1) by lia.
  subst len.
  unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
  entailer!.
  split.
  - intros _.
    split.
    + lia.
    + split.
      * rewrite H9.
        replace (Znth (1 - 1) l 0) with (Znth (1 - 1) (l ++ 0 :: nil) 0).
        2:{
          rewrite app_Znth1 by lia.
          reflexivity.
        }
        right; lia.
      * left; lia.
  - intros _.
    reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  subst retval.
  unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
  entailer!.
  split.
  - intros Hfalse.
    discriminate.
  - intros [_ [Halpha _]].
    assert (Hlast: Znth (Zlength l - 1) l 0 = Znth (len - 1) (l ++ 0 :: nil) 0).
    { rewrite H8.
      rewrite app_Znth1 by lia.
      reflexivity. }
    destruct Halpha as [[Ha1 Ha2] | [Ha1 Ha2]].
    + rewrite Hlast in Ha1.
      rewrite Hlast in Ha2.
      lia.
    + rewrite Hlast in Ha1.
      rewrite Hlast in Ha2.
      lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  subst retval.
  unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
  entailer!.
  split.
  - intros Hfalse.
    discriminate.
  - intros [_ [Halpha _]].
    assert (Hlast: Znth (Zlength l - 1) l 0 = Znth (len - 1) (l ++ 0 :: nil) 0).
    { rewrite H7.
      rewrite app_Znth1 by lia.
      reflexivity. }
    destruct Halpha as [[Ha1 Ha2] | [Ha1 Ha2]].
    + rewrite Hlast in Ha1.
      rewrite Hlast in Ha2.
      lia.
    + rewrite Hlast in Ha1.
      rewrite Hlast in Ha2.
      lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  subst retval.
  unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
  entailer!.
  split.
  - intros Hfalse.
    discriminate.
  - intros [_ [Halpha _]].
    assert (Hlast: Znth (Zlength l - 1) l 0 = Znth (len - 1) (l ++ 0 :: nil) 0).
    { rewrite H5.
      rewrite app_Znth1 by lia.
      reflexivity. }
    destruct Halpha as [[Ha1 Ha2] | [Ha1 Ha2]].
    + rewrite Hlast in Ha1.
      rewrite Hlast in Ha2.
      lia.
    + rewrite Hlast in Ha1.
      rewrite Hlast in Ha2.
      lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  subst retval.
  unfold problem_134_spec, bool_of, ends_with_single_letter.
  entailer!.
Qed.
