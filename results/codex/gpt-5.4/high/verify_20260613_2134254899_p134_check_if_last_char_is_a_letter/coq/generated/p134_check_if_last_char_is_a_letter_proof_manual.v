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
From SimpleC.EE.CAV.verify_20260613_2134254899_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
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
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 < Zlength l) by lia.
      repeat match goal with
      | H : context [Znth (Zlength l - 2) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * discriminate.
      * intros [_ [_ [Hlen1 | Hspace]]].
        { lia. }
        { exfalso; congruence. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 < Zlength l) by lia.
      repeat match goal with
      | H : context [Znth (Zlength l - 2) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * discriminate.
      * intros [_ [_ [Hlen1 | Hspace]]].
        { lia. }
        { exfalso; congruence. }
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 < Zlength l) by lia.
      repeat match goal with
      | H : context [Znth (Zlength l - 2) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H by lia
      | H : context [Znth (Zlength l - 1) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * intros _.
        split.
        { lia. }
        split.
        {
          assert (Halpha : 65 <= Znth (Zlength l - 1) l 0 <= 90) by lia.
          left; exact Halpha.
        }
        { right; auto. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 < Zlength l) by lia.
      repeat match goal with
      | H : context [Znth (Zlength l - 2) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H by lia
      | H : context [Znth (Zlength l - 1) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * intros _.
        split.
        { lia. }
        split.
        {
          assert (Halpha : 97 <= Znth (Zlength l - 1) l 0 <= 122) by lia.
          right; exact Halpha.
        }
        { right; auto. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = 1 |- _ => rewrite H in *
      end.
      assert (Hzlen : Zlength l = 1) by lia.
      rewrite Hzlen in *.
      simpl in *.
      assert (Hlast : Znth 0 l 0 = Znth 0 (app l (cons 0 nil)) 0).
      { symmetry. rewrite app_Znth1 by lia. reflexivity. }
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * intros _.
        split.
        { lia. }
        split.
        {
          left.
          rewrite Hzlen.
          simpl.
          rewrite Hlast.
          split; lia.
        }
        { left; exact Hzlen. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = 1 |- _ => rewrite H in *
      end.
      assert (Hzlen : Zlength l = 1) by lia.
      rewrite Hzlen in *.
      simpl in *.
      assert (Hlast : Znth 0 l 0 = Znth 0 (app l (cons 0 nil)) 0).
      { symmetry. rewrite app_Znth1 by lia. reflexivity. }
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * intros _.
        split.
        { lia. }
        split.
        {
          right.
          rewrite Hzlen.
          simpl.
          rewrite Hlast.
          split; lia.
        }
        { left; exact Hzlen. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 <= Zlength l) by lia.
      repeat match goal with
      | H0 : context [Znth (Zlength l - 1) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H0 by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * discriminate.
      * intros [_ [Halpha _]].
        destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 <= Zlength l) by lia.
      repeat match goal with
      | H0 : context [Znth (Zlength l - 1) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H0 by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * discriminate.
      * intros [_ [Halpha _]].
        destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 : p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = len |- _ => rewrite H in *
      end.
      match goal with
      | H : Zlength l = len |- _ => rewrite <- H in *
      end.
      assert (1 <= Zlength l) by lia.
      repeat match goal with
      | H0 : context [Znth (Zlength l - 1) (app l (cons 0 nil)) 0] |- _ =>
          rewrite app_Znth1 in H0 by lia
      end.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * discriminate.
      * intros [_ [Halpha _]].
        destruct Halpha as [[Hlo Hhi] | [Hlo Hhi]]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 : p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | H : retval = 0 |- _ => rewrite H in *
      end.
      assert (Zlength l = 0) by lia.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl.
      split.
      * discriminate.
      * intros [Hlen _].
        lia.
Qed.
