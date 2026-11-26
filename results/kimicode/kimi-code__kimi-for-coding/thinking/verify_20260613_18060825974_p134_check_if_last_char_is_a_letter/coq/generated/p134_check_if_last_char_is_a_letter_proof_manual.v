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
From SimpleC.EE.CAV.verify_20260613_18060825974_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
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
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros Hcontra. discriminate Hcontra.
      * intros [_ [_ Hdisj]].
        destruct Hdisj as [Hlen1 | Hprev32]; [lia |].
        assert (Hidx : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        rewrite <- Hidx in H.
        match goal with
        | [ H9 : Zlength l = len |- _ ] => rewrite H9 in H; rewrite H9 in Hprev32
        end.
        exfalso. apply H. exact Hprev32.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros Hcontra. discriminate Hcontra.
      * intros [_ [_ Hdisj]].
        destruct Hdisj as [Hlen1 | Hprev32]; [lia |].
        assert (Hidx : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        rewrite <- Hidx in H.
        match goal with
        | [ H9 : Zlength l = len |- _ ] => rewrite H9 in H; rewrite H9 in Hprev32
        end.
        exfalso. apply H. exact Hprev32.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros _.
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        assert (Hprev : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        repeat split.
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; lia
          end. }
        { rewrite Hlast. left; lia. }
        { right. rewrite Hprev. match goal with
          | [ H : Znth (retval - 2) (app l (cons 0 nil)) 0 = 32 |- _ ] => exact H
          end. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros _.
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        assert (Hprev : Znth (Zlength l - 2) l 0 = Znth (retval - 2) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        repeat split.
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; lia
          end. }
        { rewrite Hlast. right; lia. }
        { right. rewrite Hprev. match goal with
          | [ H : Znth (retval - 2) (app l (cons 0 nil)) 0 = 32 |- _ ] => exact H
          end. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros _.
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        repeat split.
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; lia
          end. }
        { rewrite Hlast. left; lia. }
        { match goal with
          | [ H : retval = 1 |- _ ] => left; lia
          end. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros _.
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        repeat split.
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; lia
          end. }
        { rewrite Hlast. right; lia. }
        { match goal with
          | [ H : retval = 1 |- _ ] => left; lia
          end. }
      * intros _. reflexivity.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros Hcontra. discriminate Hcontra.
      * intros [_ [Halpha _]].
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        rewrite Hlast in Halpha.
        destruct Halpha as [Hup | Hlow]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros Hcontra. discriminate Hcontra.
      * intros [_ [Halpha _]].
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        rewrite Hlast in Halpha.
        destruct Halpha as [Hup | Hlow]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 : p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros Hcontra. discriminate Hcontra.
      * intros [_ [Halpha _]].
        assert (Hlast : Znth (Zlength l - 1) l 0 = Znth (retval - 1) (app l (cons 0 nil)) 0).
        { match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H
          end.
          match goal with
          | [ H : retval = len |- _ ] => rewrite <- H
          end.
          symmetry. apply app_Znth1.
          match goal with
          | [ H : Zlength l = len |- _ ] => rewrite H; try nia; lia
          end. }
        rewrite Hlast in Halpha.
        destruct Halpha as [Hup | Hlow]; lia.
Qed.

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 : p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | [ H : forall k, _ <= k < _ -> Znth k _ 0 <> 0 |- _ ] => apply H; lia
      end.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      split.
      * intros Hcontra. discriminate Hcontra.
      * intros [Hlen _].
        match goal with
        | [ H : Zlength l = len |- _ ] => rewrite H in Hlen
        end.
        lia.
Qed.
