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
From SimpleC.EE.CAV.verify_20260614_1643272079_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
Require Import p134_check_if_last_char_is_a_letter.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 :
  p134_check_if_last_char_is_a_letter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hfalse. apply Z.eqb_eq in Hfalse. lia.
      * intro Hends.
        exfalso.
        destruct Hends as [Hpos [Halpha [Hlen1 | Hspace]]].
        -- lia.
        -- match goal with
           | Hrv: ?retval = ?len,
             Hlen: Zlength ?l = ?len,
             Hnot: (Znth (?retval - 2) (app ?l ((cons (0) (nil)))) 0 <> 32) |- _ =>
               assert (Hlen_ge2 : 2 <= len) by lia;
               rewrite Hrv in Hnot;
               rewrite app_Znth1 in Hnot by lia;
               rewrite Hlen in Hspace;
               congruence
           end.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 :
  p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hfalse. apply Z.eqb_eq in Hfalse. lia.
      * intro Hends.
        exfalso.
        destruct Hends as [Hpos [Halpha [Hlen1 | Hspace]]].
        -- lia.
        -- match goal with
           | Hrv: ?retval = ?len,
             Hlen: Zlength ?l = ?len,
             Hnot: (Znth (?retval - 2) (app ?l ((cons (0) (nil)))) 0 <> 32) |- _ =>
               assert (Hlen_ge2 : 2 <= len) by lia;
               rewrite Hrv in Hnot;
               rewrite app_Znth1 in Hnot by lia;
               rewrite Hlen in Hspace;
               congruence
           end.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 :
  p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hx.
        repeat split.
        -- lia.
        -- match goal with
           | Hrv: ?retval = ?len,
             Hlen: Zlength ?l = ?len,
             Hlo: Znth (?retval - 1) (app ?l ((cons (0) (nil)))) 0 <= 90,
             Hhi: Znth (?retval - 1) (app ?l ((cons (0) (nil)))) 0 >= 65 |- _ =>
               rewrite Hrv in Hlo;
               rewrite Hrv in Hhi;
               rewrite app_Znth1 in Hlo by lia;
               rewrite app_Znth1 in Hhi by lia;
               rewrite Hlen;
               left; split; lia
           end.
        -- right.
           match goal with
           | Hrv: ?retval = ?len,
             Hlen: Zlength ?l = ?len,
             Hspace: (Znth (?retval - 2) (app ?l ((cons (0) (nil)))) 0 = 32) |- _ =>
               rewrite Hrv in Hspace;
               rewrite app_Znth1 in Hspace by lia;
               rewrite Hlen;
               exact Hspace
           end.
      * intro Hx. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 :
  p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hx.
        repeat split.
        -- lia.
        -- rewrite H6 in H1; rewrite H6 in H2; rewrite H6 in H3.
           rewrite app_Znth1 in H1 by lia.
           rewrite app_Znth1 in H2 by lia.
           rewrite app_Znth1 in H3 by lia.
           rewrite H10.
           right; split; lia.
        -- right.
           match goal with
           | Hrv: ?retval = ?len,
             Hlen: Zlength ?l = ?len,
             Hspace: (Znth (?retval - 2) (app ?l ((cons (0) (nil)))) 0 = 32) |- _ =>
               rewrite Hrv in Hspace;
               rewrite app_Znth1 in Hspace by lia;
               rewrite Hlen;
               exact Hspace
           end.
      * intro Hx. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 :
  p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hx.
        repeat split.
        -- lia.
        -- rewrite H4 in H0; rewrite H4 in H1; rewrite H4 in H2.
           rewrite app_Znth1 in H0 by lia.
           rewrite app_Znth1 in H1 by lia.
           rewrite app_Znth1 in H2 by lia.
           rewrite H8.
           left; split; lia.
        -- left; lia.
      * intro Hx. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 :
  p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hx.
        repeat split.
        -- lia.
        -- rewrite H5 in H0; rewrite H5 in H1; rewrite H5 in H2.
           rewrite app_Znth1 in H0 by lia.
           rewrite app_Znth1 in H1 by lia.
           rewrite app_Znth1 in H2 by lia.
           rewrite H9.
           right; split; lia.
        -- left; lia.
      * intro Hx. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 :
  p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hfalse. apply Z.eqb_eq in Hfalse. lia.
      * intro Hends.
        exfalso.
        destruct Hends as [Hpos [Halpha Htail]].
        match goal with
        | Hrv: ?retval = ?len,
          Hlen: Zlength ?l = ?len,
          Hgt: (Znth (?retval - 1) (app ?l ((cons (0) (nil)))) 0 > 122) |- _ =>
            rewrite Hrv in Hgt;
            rewrite app_Znth1 in Hgt by lia;
            rewrite Hlen in Halpha;
            destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]];
            lia
        end.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 :
  p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hfalse. apply Z.eqb_eq in Hfalse. lia.
      * intro Hends.
        exfalso.
        destruct Hends as [Hpos [Halpha Htail]].
        match goal with
        | Hrv: ?retval = ?len,
          Hlen: Zlength ?l = ?len,
          Hlt: (Znth (?retval - 1) (app ?l ((cons (0) (nil)))) 0 < 97),
          Hgt: (Znth (?retval - 1) (app ?l ((cons (0) (nil)))) 0 > 90) |- _ =>
            rewrite Hrv in Hlt;
            rewrite Hrv in Hgt;
            rewrite app_Znth1 in Hlt by lia;
            rewrite app_Znth1 in Hgt by lia;
            rewrite Hlen in Halpha;
            destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]];
            lia
        end.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 :
  p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hfalse. apply Z.eqb_eq in Hfalse. lia.
      * intro Hends.
        exfalso.
        destruct Hends as [Hpos [Halpha Htail]].
        match goal with
        | Hrv: ?retval = ?len,
          Hlen: Zlength ?l = ?len,
          Hlt: (Znth (?retval - 1) (app ?l ((cons (0) (nil)))) 0 < 65) |- _ =>
            rewrite Hrv in Hlt;
            rewrite app_Znth1 in Hlt by lia;
            rewrite Hlen in Halpha;
            destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]];
            lia
        end.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 :
  p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intro Hfalse. apply Z.eqb_eq in Hfalse. lia.
      * intro Hends.
        exfalso.
        destruct Hends as [Hpos _].
        lia.
Qed.
