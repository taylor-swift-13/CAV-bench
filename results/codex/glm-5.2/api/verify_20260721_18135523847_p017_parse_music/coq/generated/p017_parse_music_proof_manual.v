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
From SimpleC.EE.CAV.verify_20260721_18135523847_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p017_parse_music.
From SimpleC.EE.CAV.verify_20260721_18135523847_p017_parse_music Require Import p017_parse_music_lib.
Local Open Scope sac.

Ltac prove_step_pre := split; lia.

Ltac subst_state :=
  match goal with
  | H : ?s = music_prefix_state ?i ?l |- _ => rewrite <- H
  end.

Ltac subst_output :=
  match goal with
  | H : ?o = music_prefix_output ?i ?l |- _ => rewrite <- H
  end.

Ltac subst_znth :=
  match goal with
  | |- context[Znth ?i ?l 0] =>
    rewrite <- (Znth_app1_cons i l 0) by prove_step_pre
  end.

Ltac eval_eqb :=
  repeat (
    first [
      match goal with
      | |- context [Z.eqb ?x ?y] =>
        let H := fresh "Hneq" in
        assert (H : (x =? y)%Z = false) by (apply Z.eqb_neq; lia);
        rewrite H
      end
    | match goal with
      | |- context [Z.eqb ?x ?y] =>
        let H := fresh "Heq" in
        assert (H : (x =? y)%Z = true) by (apply Z.eqb_eq; lia);
        rewrite H
      end
    | fail
    ]
  ); simpl.

Ltac prove_size :=
  rewrite Zlength_app, Zlength_cons; simpl; lia.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process. Exists nil. Exists 0. entailer!.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (retval_3 + 1)).
  match goal with H : retval_3 = len |- _ => rewrite H in * end.
  match goal with H : music_string_pre = orig |- _ => rewrite H in * end.
  entailer!. sep_apply_r_atomic (proj2 (IntArray.seg_empty retval_2 0 0)). entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Proof.
  pre_process. Exists (app output_l_2 (cons 1 nil)). Exists (sz_2 + 1). entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - prove_size.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Proof.
  pre_process. Exists (app output_l_2 (cons 2 nil)). Exists (sz_2 + 1). entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - prove_size.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Proof.
  pre_process. Exists (app output_l_2 (cons 4 nil)). Exists (sz_2 + 1). entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - prove_size.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Proof.
  pre_process. Exists output_l_2. Exists sz_2. entailer!.
  - rewrite (music_prefix_output_step i l) by prove_step_pre. subst_state. subst_output.
    subst_znth. unfold music_step_output, music_final_output. eval_eqb. reflexivity.
  - rewrite (music_prefix_state_step i l) by prove_step_pre. subst_state.
    subst_znth. unfold note_state_step. eval_eqb. reflexivity.
Qed.

Lemma proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Proof.
  pre_process. Exists data_2. Exists (app output_l_2 (cons 4 nil)). Exists (sz + 1). entailer!.
  - unfold problem_17_spec. rewrite music_output_eq.
    match goal with H : Zlength l = len |- _ => rewrite H end.
    assert (Hi : i = len) by lia. rewrite <- Hi.
    subst_state. subst_output.
    unfold music_final_output. eval_eqb. reflexivity.
  - prove_size.
Qed.

Lemma proof_of_p017_parse_music_return_wit_2 : p017_parse_music_return_wit_2.
Proof.
  pre_process. Exists data_2. Exists (app output_l_2 (cons 2 nil)). Exists (sz + 1). entailer!.
  - unfold problem_17_spec. rewrite music_output_eq.
    match goal with H : Zlength l = len |- _ => rewrite H end.
    assert (Hi : i = len) by lia. rewrite <- Hi.
    subst_state. subst_output.
    unfold music_final_output. eval_eqb. reflexivity.
  - prove_size.
Qed.

Lemma proof_of_p017_parse_music_return_wit_3 : p017_parse_music_return_wit_3.
Proof.
  pre_process. Exists data_2. Exists (app output_l_2 (cons 1 nil)). Exists (sz + 1). entailer!.
  - unfold problem_17_spec. rewrite music_output_eq.
    match goal with H : Zlength l = len |- _ => rewrite H end.
    assert (Hi : i = len) by lia. rewrite <- Hi.
    subst_state. subst_output.
    unfold music_final_output. eval_eqb. reflexivity.
  - prove_size.
Qed.

Lemma proof_of_p017_parse_music_return_wit_4 : p017_parse_music_return_wit_4.
Proof.
  pre_process. Exists data_2. Exists output_l_2. Exists sz. entailer!.
  - unfold problem_17_spec. rewrite music_output_eq.
    match goal with H : Zlength l = len |- _ => rewrite H end.
    assert (Hi : i = len) by lia. rewrite <- Hi.
    subst_state. subst_output.
    unfold music_final_output. eval_eqb. reflexivity.
Qed.
