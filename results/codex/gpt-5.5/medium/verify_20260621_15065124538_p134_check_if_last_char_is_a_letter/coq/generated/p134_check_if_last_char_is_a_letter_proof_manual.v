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
From SimpleC.EE.CAV.verify_20260621_15065124538_p134_check_if_last_char_is_a_letter Require Import p134_check_if_last_char_is_a_letter_goal.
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
  match goal with
  | H: Znth (_ - 2) (app l (cons 0 nil)) 0 <> 32 |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [discriminate |].
      intros [_ [_ [Hlen1 | Hprev]]].
      * lia.
      * match goal with
        | H: Znth (retval - 2) l 0 <> 32 |- _ =>
            replace (Zlength l - 2) with (retval - 2) in Hprev by lia;
            contradiction
        end.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Proof.
  pre_process.
  match goal with
  | H: Znth (_ - 2) (app l (cons 0 nil)) 0 <> 32 |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [discriminate |].
      intros [_ [_ [Hlen1 | Hprev]]].
      * lia.
      * match goal with
        | H: Znth (retval - 2) l 0 <> 32 |- _ =>
            replace (Zlength l - 2) with (retval - 2) in Hprev by lia;
            contradiction
        end.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  | H: context [Znth (_ - 2) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [| reflexivity].
      intro Htrivial. repeat split; try lia.
      * replace (Zlength l - 1) with (retval - 1) by lia.
        left; lia.
      * right.
        replace (Zlength l - 2) with (retval - 2) by lia.
        assumption.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  | H: context [Znth (_ - 2) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [| reflexivity].
      intro Htrivial. repeat split; try lia.
      * replace (Zlength l - 1) with (retval - 1) by lia.
        right; lia.
      * right.
        replace (Zlength l - 2) with (retval - 2) by lia.
        assumption.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [| reflexivity].
      intro Htrivial. repeat split; try lia.
      replace (Zlength l - 1) with (retval - 1) by lia.
      left; lia.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [| reflexivity].
      intro Htrivial. repeat split; try lia.
      replace (Zlength l - 1) with (retval - 1) by lia.
      right; lia.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [discriminate |].
      intros [_ [Halpha _]].
      replace (Zlength l - 1) with (retval - 1) in Halpha by lia.
      destruct Halpha; lia.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [discriminate |].
      intros [_ [Halpha _]].
      replace (Zlength l - 1) with (retval - 1) in Halpha by lia.
      destruct Halpha; lia.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_9 : p134_check_if_last_char_is_a_letter_return_wit_9.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth (_ - 1) (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter, is_alpha.
      simpl. split; [discriminate |].
      intros [_ [Halpha _]].
      replace (Zlength l - 1) with (retval - 1) in Halpha by lia.
      destruct Halpha; lia.
Qed. 

Lemma proof_of_p134_check_if_last_char_is_a_letter_return_wit_10 : p134_check_if_last_char_is_a_letter_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full txt_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_134_spec, bool_of, ends_with_single_letter.
      simpl. split; [discriminate |].
      intros [Hlen_pos _]. lia.
Qed. 
