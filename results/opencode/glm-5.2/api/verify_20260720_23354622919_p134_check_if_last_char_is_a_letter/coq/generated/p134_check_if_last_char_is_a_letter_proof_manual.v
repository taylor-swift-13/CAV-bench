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
From SimpleC.EE.CAV.verify_20260720_23354622919_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p134_check_if_last_char_is_a_letter.
Local Open Scope sac.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 : p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      assert (Hconv2 : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hf. apply Z.eqb_eq in Hf. lia. }
      { intro Hf. destruct Hf as [Hle [Halpha Hd]].
        apply Z.eqb_eq.
        destruct Hd as [Hd1 | Hd2].
        - lia.
        - rewrite Hconv2 in Hd2. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      assert (Hconv2 : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hf. apply Z.eqb_eq in Hf. lia. }
      { intro Hf. destruct Hf as [Hle [Halpha Hd]].
        apply Z.eqb_eq.
        destruct Hd as [Hd1 | Hd2].
        - lia.
        - rewrite Hconv2 in Hd2. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      assert (Hconv2 : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hign.
        repeat split.
        - lia.
        - left. rewrite Hconv1. split; lia.
        - right. rewrite Hconv2. exact H. }
      { intro Hign. apply Z.eqb_eq. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      assert (Hconv2 : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hign.
        repeat split.
        - lia.
        - right. rewrite Hconv1. split; lia.
        - right. rewrite Hconv2. exact H. }
      { intro Hign. apply Z.eqb_eq. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hign.
        repeat split.
        - lia.
        - left. rewrite Hconv1. split; lia.
        - left. lia. }
      { intro Hign. apply Z.eqb_eq. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hign.
        repeat split.
        - lia.
        - right. rewrite Hconv1. split; lia.
        - left. lia. }
      { intro Hign. apply Z.eqb_eq. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hf. apply Z.eqb_eq in Hf. lia. }
      { intro Hf. destruct Hf as [Hle [Halpha Hd]].
        apply Z.eqb_eq.
        destruct Halpha as [Ha | Hb].
        - rewrite Hconv1 in Ha. lia.
        - rewrite Hconv1 in Hb. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hf. apply Z.eqb_eq in Hf. lia. }
      { intro Hf. destruct Hf as [Hle [Halpha Hd]].
        apply Z.eqb_eq.
        destruct Halpha as [Ha | Hb].
        - rewrite Hconv1 in Ha. lia.
        - rewrite Hconv1 in Hb. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 : p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hrl : retval = Zlength l) by lia.
      assert (Hconv1 : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (l ++ 0 :: nil) 0)
        by (rewrite Hrl; symmetry; apply app_Znth1; lia).
      split.
      { intro Hf. apply Z.eqb_eq in Hf. lia. }
      { intro Hf. destruct Hf as [Hle [Halpha Hd]].
        apply Z.eqb_eq.
        destruct Halpha as [Ha | Hb].
        - rewrite Hconv1 in Ha. lia.
        - rewrite Hconv1 in Hb. lia. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 : p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      assert (Hzlen : Zlength l = 0) by lia.
      split.
      { intro Hf. apply Z.eqb_eq in Hf. lia. }
      { intro Hf. destruct Hf as [Hle _]. apply Z.eqb_eq. lia. }
Qed.
