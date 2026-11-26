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
From SimpleC.EE.CAV.verify_20260722_05465032728_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p134_check_if_last_char_is_a_letter.
Local Open Scope sac.

(* wit_10: retval = 0, len = 0 -> returns 0. Zlength l = 0 so not ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 : p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. exfalso. apply Z.eqb_eq in Hf. lia. }
      { intro Hsl. destruct Hsl as [Hge _]. exfalso. lia. }
Qed.

(* wit_9: last char < 65, not is_alpha -> returns 0. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 : p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx : 0 <= retval - 1 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H.
      rewrite Hrv in H.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. exfalso. apply Z.eqb_eq in Hf. lia. }
      { intro Hsl. destruct Hsl as [Hge [Halpha _]].
        exfalso. destruct Halpha as [[Hlo _] | [Hlo _]]; lia. }
Qed.

(* wit_8: 90 < last char < 97, not is_alpha -> returns 0. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx : 0 <= retval - 1 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H.
      rewrite Hrv in H.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H0.
      rewrite Hrv in H0.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. exfalso. apply Z.eqb_eq in Hf. lia. }
      { intro Hsl. destruct Hsl as [Hge [Halpha _]].
        exfalso. destruct Halpha as [[_ Hhi] | [Hlo _]].
        - lia.
        - lia. }
Qed.

(* wit_7: last char > 122, not is_alpha -> returns 0. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx : 0 <= retval - 1 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H.
      rewrite Hrv in H.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. exfalso. apply Z.eqb_eq in Hf. lia. }
      { intro Hsl. destruct Hsl as [Hge [Halpha _]].
        exfalso. destruct Halpha as [[_ Hhi] | [_ Hhi]]; lia. }
Qed.

(* wit_5: retval = 1, 65 <= last char <= 90 -> returns 1. ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx : 0 <= retval - 1 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H1.
      rewrite Hrv in H1.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H2.
      rewrite Hrv in H2.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hx. split.
        { lia. }
        split.
        { left. split; lia. }
        { left. lia. } }
      { intro Hx. reflexivity. }
Qed.

(* wit_6: retval = 1, 97 <= last char <= 122 -> returns 1. ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx : 0 <= retval - 1 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H0.
      rewrite Hrv in H0.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx) in H1.
      rewrite Hrv in H1.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hx. split.
        { lia. }
        split.
        { right. split; lia. }
        { left. lia. } }
      { intro Hx. reflexivity. }
Qed.

(* wit_3: 65 <= last char <= 90, txt[n-2] = 32, len >= 2 -> returns 1. ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx1 : 0 <= retval - 1 < Zlength l) by lia.
      assert (Hidx2 : 0 <= retval - 2 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx1) in H2.
      rewrite Hrv in H2.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx1) in H3.
      rewrite Hrv in H3.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 2) Hidx2) in H.
      rewrite Hrv in H.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hx. split.
        { lia. }
        split.
        { left. split; lia. }
        { right. exact H. } }
      { intro Hx. reflexivity. }
Qed.

(* wit_4: 97 <= last char <= 122, txt[n-2] = 32, len >= 2 -> returns 1. ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx1 : 0 <= retval - 1 < Zlength l) by lia.
      assert (Hidx2 : 0 <= retval - 2 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx1) in H1.
      rewrite Hrv in H1.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 1) Hidx1) in H2.
      rewrite Hrv in H2.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 2) Hidx2) in H.
      rewrite Hrv in H.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hx. split.
        { lia. }
        split.
        { right. split; lia. }
        { right. exact H. } }
      { intro Hx. reflexivity. }
Qed.

(* wit_1: 65 <= last char <= 90, txt[n-2] <> 32, len >= 2 -> returns 0. not ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 : p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx2 : 0 <= retval - 2 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 2) Hidx2) in H.
      rewrite Hrv in H.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. exfalso. apply Z.eqb_eq in Hf. lia. }
      { intro Hsl. destruct Hsl as [Hge [_ Hdisj]].
        exfalso. destruct Hdisj as [Hlen1 | Hspace].
        - lia.
        - lia. }
Qed.

(* wit_2: 97 <= last char <= 122, txt[n-2] <> 32, len >= 2 -> returns 0. not ends_with_single_letter. *)
Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hrv : retval = Zlength l) by lia.
      assert (Hidx2 : 0 <= retval - 2 < Zlength l) by lia.
      rewrite (app_Znth1 0 l (0 :: nil) (retval - 2) Hidx2) in H.
      rewrite Hrv in H.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      { intro Hf. exfalso. apply Z.eqb_eq in Hf. lia. }
      { intro Hsl. destruct Hsl as [Hge [_ Hdisj]].
        exfalso. destruct Hdisj as [Hlen1 | Hspace].
        - lia.
        - lia. }
Qed.
