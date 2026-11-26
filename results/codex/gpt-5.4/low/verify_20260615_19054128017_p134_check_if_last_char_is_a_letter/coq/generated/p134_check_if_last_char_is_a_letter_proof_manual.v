Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_19054128017_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p134_check_if_last_char_is_a_letter.
Local Open Scope sac.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 :
  p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    split; intro Hbad.
    + discriminate.
    + destruct Hbad as [_ [_ [Hone | Hspace]]].
      * lia.
      * replace (retval - 2) with (Zlength l - 2) in H by lia.
        rewrite app_Znth1 in H by lia.
        congruence.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 :
  p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    split; intro Hbad.
    + discriminate.
    + destruct Hbad as [_ [_ [Hone | Hspace]]].
      * lia.
      * replace (retval - 2) with (Zlength l - 2) in H by lia.
        rewrite app_Znth1 in H by lia.
        congruence.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 :
  p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
    { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
    assert (Hprev : Znth (Zlength l - 2) l 0 = 32).
    { replace (retval - 2) with (Zlength l - 2) in H by lia. rewrite app_Znth1 in H by lia. exact H. }
    split; intro Hret.
    + split.
      * lia.
      * split.
        { rewrite Hlast. left. lia. }
        { right. exact Hprev. }
    + reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 :
  p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
    { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
    assert (Hprev : Znth (Zlength l - 2) l 0 = 32).
    { replace (retval - 2) with (Zlength l - 2) in H by lia. rewrite app_Znth1 in H by lia. exact H. }
    split; intro Hret.
    + split.
      * lia.
      * split.
        { rewrite Hlast. right. lia. }
        { right. exact Hprev. }
    + reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 :
  p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
    { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
    split; intro Hret.
    + split.
      * lia.
      * split.
        { rewrite Hlast. left. lia. }
        { left. lia. }
    + reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 :
  p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
    { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
    split; intro Hret.
    + split.
      * lia.
      * split.
        { rewrite Hlast. right. lia. }
        { left. lia. }
    + reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 :
  p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    split; intro Hbad.
    + discriminate.
    + destruct Hbad as [_ [Hal _]].
      assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
      { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
      rewrite Hlast in Hal.
      destruct Hal as [[? ?] | [? ?]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 :
  p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    split; intro Hbad.
    + discriminate.
    + destruct Hbad as [_ [Hal _]].
      assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
      { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
      rewrite Hlast in Hal.
      destruct Hal as [[? ?] | [? ?]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 :
  p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    split; intro Hbad.
    + discriminate.
    + destruct Hbad as [_ [Hal _]].
      assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0).
      { replace (retval - 1) with (Zlength l - 1) by lia. symmetry. rewrite app_Znth1; lia. }
      rewrite Hlast in Hal.
      destruct Hal as [[? ?] | [? ?]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 :
  p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
    unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
    split; intro Hbad.
    + discriminate.
    + destruct Hbad as [Hlen _].
      lia.
Qed.
