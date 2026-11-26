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
From SimpleC.EE.CAV.verify_20260702_2221226181_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p017_parse_music.
Local Open Scope sac.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite H0, H4.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - rewrite Zlength_nil.
    cancel.
  - split_pures; dump_pre_spatial; try rewrite Zlength_nil in *; try lia; try assumption.
    + unfold music_prefix_output.
      simpl.
      reflexivity.
    + unfold music_prefix_state.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 0)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    rewrite H2.
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | |- context [Z.eqb ?a ?b] =>
        destruct (Z.eqb_spec a b); subst; try lia; simpl
    end.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 =
    (app output_l_2 (1 :: nil), 0)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists (app output_l_2 (1 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 =
    (app output_l_2 (2 :: nil), 0)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists (app output_l_2 (2 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 =
    (app output_l_2 (4 :: nil), 0)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists (app output_l_2 (4 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 1)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 3)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 2)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 4)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 5)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    match goal with
    | Hneq32 : Znth i (l ++ 0 :: nil) 0 <> 32 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32) as [Heq32|Hneq32'];
        [exfalso; apply Hneq32; exact Heq32 |]
    end.
    simpl.
    match goal with
    | Hneq124 : Znth i (l ++ 0 :: nil) 0 <> 124 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 124) as [Heq124|Hneq124'];
        [exfalso; apply Hneq124; exact Heq124 |]
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 5)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    match goal with
    | Hneq32 : Znth i (l ++ 0 :: nil) 0 <> 32 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32) as [Heq32|Hneq32'];
        [exfalso; apply Hneq32; exact Heq32 |]
    end.
    simpl.
    match goal with
    | Hneq124 : Znth i (l ++ 0 :: nil) 0 <> 124 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 124) as [Heq124|Hneq124'];
        [exfalso; apply Hneq124; exact Heq124 |]
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 5)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    match goal with
    | Hneq32 : Znth i (l ++ 0 :: nil) 0 <> 32 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32) as [Heq32|Hneq32'];
        [exfalso; apply Hneq32; exact Heq32 |]
    end.
    simpl.
    match goal with
    | Hneq111 : Znth i (l ++ 0 :: nil) 0 <> 111 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 111) as [Heq111|Hneq111'];
        [exfalso; apply Hneq111; exact Heq111 |]
    end.
    simpl.
    match goal with
    | Hneq46 : Znth i (l ++ 0 :: nil) 0 <> 46 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 46) as [Heq46|Hneq46'];
        [exfalso; apply Hneq46; exact Heq46 |]
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hscan_snoc :
    forall xs out0 st ch,
      music_scan_aux (xs ++ ch :: nil) out0 st =
      music_scan_aux (ch :: nil) (fst (music_scan_aux xs out0 st))
        (snd (music_scan_aux xs out0 st))).
  {
    intros xs.
    induction xs as [|x xs IH]; intros out0 st ch; simpl.
    - reflexivity.
    - rewrite IH.
      reflexivity.
  }
  assert (Hscan_next :
    music_scan_aux (sublist 0 (i + 1) l) nil 0 = (output_l_2, 5)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by (try rewrite Hlen; lia).
    rewrite (sublist_single 0 i l) by (rewrite Hlen; lia).
    rewrite Hscan_snoc.
    match goal with
    | Hout : output_l_2 = music_prefix_output _ _,
      Hstate : state = music_prefix_state _ _ |- _ =>
        unfold music_prefix_output in Hout;
        unfold music_prefix_state in Hstate;
        rewrite <- Hout, <- Hstate
    end.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by (rewrite Hlen; lia).
    simpl.
    unfold music_step_output, music_final_output, note_state_step.
    repeat match goal with
    | H : state = 0 |- _ => rewrite H
    | H : state = 1 |- _ => rewrite H
    | H : state = 2 |- _ => rewrite H
    | H : state = 3 |- _ => rewrite H
    | H : state = 4 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ => rewrite H
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ => rewrite H
    end.
    simpl.
    match goal with
    | Hneq32 : Znth i (l ++ 0 :: nil) 0 <> 32 |- _ =>
        destruct (Z.eqb_spec (Znth i (l ++ 0 :: nil) 0) 32) as [Heq32|Hneq32'];
        [exfalso; apply Hneq32; exact Heq32 |]
    end.
    simpl.
    match goal with
    | Hneq0 : state <> 0 |- _ =>
        destruct (Z.eqb_spec state 0) as [Heq0|Hneq0'];
        [exfalso; apply Hneq0; exact Heq0 |]
    end.
    simpl.
    match goal with
    | Hneq1 : state <> 1 |- _ =>
        destruct (Z.eqb_spec state 1) as [Heq1|Hneq1'];
        [exfalso; apply Hneq1; exact Heq1 |]
    end.
    simpl.
    match goal with
    | Hneq3 : state <> 3 |- _ =>
        destruct (Z.eqb_spec state 3) as [Heq3|Hneq3'];
        [exfalso; apply Hneq3; exact Heq3 |]
    end.
    simpl.
    reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold music_prefix_output.
      rewrite Hscan_next.
      reflexivity.
    + unfold music_prefix_state.
      rewrite Hscan_next.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hscan_full : (output_l_2, state) = music_scan_aux l nil 0).
  {
    repeat match goal with
    | Hout : output_l_2 = music_prefix_output _ _ |- _ => rewrite Hout
    | Hout : music_prefix_output _ _ = output_l_2 |- _ => rewrite <- Hout
    | Hstate : state = music_prefix_state _ _ |- _ => rewrite Hstate
    | Hstate : music_prefix_state _ _ = state |- _ => rewrite <- Hstate
    end;
    unfold music_prefix_output, music_prefix_state;
    rewrite (sublist_self l len) by (symmetry; exact Hlen);
    destruct (music_scan_aux l nil 0).
    reflexivity.
  }
  Exists data_2.
  Exists (app output_l_2 (4 :: nil)).
  Exists (Zlength output_l_2 + 1).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold problem_17_spec, music_output.
      rewrite <- Hscan_full.
      simpl.
      unfold music_final_output.
      repeat match goal with
      | H : state = 0 |- _ => rewrite H
      | H : state = 1 |- _ => rewrite H
      | H : state = 2 |- _ => rewrite H
      | H : state = 3 |- _ => rewrite H
      | H : state = 4 |- _ => rewrite H
      end.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_return_wit_2 : p017_parse_music_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hscan_full : (output_l_2, state) = music_scan_aux l nil 0).
  {
    repeat match goal with
    | Hout : output_l_2 = music_prefix_output _ _ |- _ => rewrite Hout
    | Hout : music_prefix_output _ _ = output_l_2 |- _ => rewrite <- Hout
    | Hstate : state = music_prefix_state _ _ |- _ => rewrite Hstate
    | Hstate : music_prefix_state _ _ = state |- _ => rewrite <- Hstate
    end;
    unfold music_prefix_output, music_prefix_state;
    rewrite (sublist_self l len) by (symmetry; exact Hlen);
    destruct (music_scan_aux l nil 0).
    reflexivity.
  }
  Exists data_2.
  Exists (app output_l_2 (2 :: nil)).
  Exists (Zlength output_l_2 + 1).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold problem_17_spec, music_output.
      rewrite <- Hscan_full.
      simpl.
      unfold music_final_output.
      repeat match goal with
      | H : state = 0 |- _ => rewrite H
      | H : state = 1 |- _ => rewrite H
      | H : state = 2 |- _ => rewrite H
      | H : state = 3 |- _ => rewrite H
      | H : state = 4 |- _ => rewrite H
      end.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_return_wit_3 : p017_parse_music_return_wit_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hscan_full : (output_l_2, state) = music_scan_aux l nil 0).
  {
    repeat match goal with
    | Hout : output_l_2 = music_prefix_output _ _ |- _ => rewrite Hout
    | Hout : music_prefix_output _ _ = output_l_2 |- _ => rewrite <- Hout
    | Hstate : state = music_prefix_state _ _ |- _ => rewrite Hstate
    | Hstate : music_prefix_state _ _ = state |- _ => rewrite <- Hstate
    end;
    unfold music_prefix_output, music_prefix_state;
    rewrite (sublist_self l len) by (symmetry; exact Hlen);
    destruct (music_scan_aux l nil 0).
    reflexivity.
  }
  Exists data_2.
  Exists (app output_l_2 (1 :: nil)).
  Exists (Zlength output_l_2 + 1).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold problem_17_spec, music_output.
      rewrite <- Hscan_full.
      simpl.
      unfold music_final_output.
      repeat match goal with
      | H : state = 0 |- _ => rewrite H
      | H : state = 1 |- _ => rewrite H
      | H : state = 2 |- _ => rewrite H
      | H : state = 3 |- _ => rewrite H
      | H : state = 4 |- _ => rewrite H
      end.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p017_parse_music_return_wit_4 : p017_parse_music_return_wit_4.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_full.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full.
  simpl in Hlen_full.
  assert (Hlen : Zlength l = len) by lia.
  clear Hlen_full.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hscan_full : (output_l_2, state) = music_scan_aux l nil 0).
  {
    repeat match goal with
    | Hout : output_l_2 = music_prefix_output _ _ |- _ => rewrite Hout
    | Hout : music_prefix_output _ _ = output_l_2 |- _ => rewrite <- Hout
    | Hstate : state = music_prefix_state _ _ |- _ => rewrite Hstate
    | Hstate : music_prefix_state _ _ = state |- _ => rewrite <- Hstate
    end;
    unfold music_prefix_output, music_prefix_state;
    rewrite (sublist_self l len) by (symmetry; exact Hlen);
    destruct (music_scan_aux l nil 0).
    reflexivity.
  }
  Exists data_2.
  Exists output_l_2.
  Exists (Zlength output_l_2).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold problem_17_spec, music_output.
      rewrite <- Hscan_full.
      simpl.
      unfold music_final_output.
      repeat match goal with
      | H : state = 0 |- _ => rewrite H
      | H : state = 1 |- _ => rewrite H
      | H : state = 2 |- _ => rewrite H
      | H : state = 3 |- _ => rewrite H
      | H : state = 4 |- _ => rewrite H
      end.
      simpl.
      match goal with
      | Hneq1 : state <> 1 |- _ =>
          destruct (Z.eqb_spec state 1) as [Heq1|Hneq1'];
          [exfalso; apply Hneq1; exact Heq1 |]
      end.
      simpl.
      match goal with
      | Hneq2 : state <> 2 |- _ =>
          destruct (Z.eqb_spec state 2) as [Heq2|Hneq2'];
          [exfalso; apply Hneq2; exact Heq2 |]
      end.
      simpl.
      match goal with
      | Hneq4 : state <> 4 |- _ =>
          destruct (Z.eqb_spec state 4) as [Heq4|Hneq4'];
          [exfalso; apply Hneq4; exact Heq4 |]
      end.
      simpl.
      reflexivity.
Qed.
