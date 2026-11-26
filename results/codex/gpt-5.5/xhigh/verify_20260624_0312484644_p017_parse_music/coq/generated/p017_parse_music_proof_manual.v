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
From SimpleC.EE.CAV.verify_20260624_0312484644_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p017_parse_music.
Local Open Scope sac.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process. Exists (@nil Z).
  subst music_string_pre retval_3.
  change (music_prefix_output 0 l) with (@nil Z).
  change (music_prefix_state 0 l) with 0.
  change (Zlength (@nil Z)) with 0.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> len).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (((&("music_string"))) # Ptr |-> orig).
    cancel (IntArray.undef_seg retval_2 0 (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process. Exists output_l_2.
  assert (Hscan_app : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (Hsub : sublist 0 (i + 1) l = app (sublist 0 i l) (Znth i l 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity. }
  assert (Hch : Znth i l 0 = 32).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  assert (Hout_next : music_prefix_output (i + 1) l = output_l_2).
  { unfold music_prefix_output, music_prefix_state in *.
    rewrite Hsub, Hscan_app; simpl.
    match goal with
    | H : output_l_2 = fst (music_scan_aux (sublist 0 i l) nil 0) |- _ =>
        rewrite <- H
    end.
    match goal with
    | H : state = snd (music_scan_aux (sublist 0 i l) nil 0) |- _ =>
        rewrite <- H
    end.
    rewrite Hch.
    unfold music_step_output, music_final_output, note_state_step.
    destruct (Z.eqb_spec state 1); [lia|].
    destruct (Z.eqb_spec state 2); [lia|].
    destruct (Z.eqb_spec state 4); [lia|].
    reflexivity. }
  assert (Hstate_next : music_prefix_state (i + 1) l = 0).
  { unfold music_prefix_state, music_prefix_output in *.
    rewrite Hsub, Hscan_app; simpl.
    match goal with
    | H : state = snd (music_scan_aux (sublist 0 i l) nil 0) |- _ =>
        rewrite <- H
    end.
    rewrite Hch.
    unfold music_step_output, music_final_output, note_state_step.
    rewrite Z.eqb_refl. reflexivity. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_next).
  replace (music_prefix_state (i + 1) l) with 0 by (symmetry; exact Hstate_next).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists (app output_l_2 (1 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl.
  assert (Hch : Znth i l 0 = 32).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 32 output_l_2 4 ltac:(lia) ltac:(lia) (eq_sym Hch) H15 H16)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = app output_l_2 (1 :: nil)).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 0).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with (app output_l_2 (1 :: nil)) by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 0 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength output_l_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (1 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists (app output_l_2 (2 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl.
  assert (Hch : Znth i l 0 = 32).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 32 output_l_2 2 ltac:(lia) ltac:(lia) (eq_sym Hch) H14 H15)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = app output_l_2 (2 :: nil)).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 0).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with (app output_l_2 (2 :: nil)) by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 0 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength output_l_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (2 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists (app output_l_2 (4 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl.
  assert (Hch : Znth i l 0 = 32).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 32 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 32 output_l_2 1 ltac:(lia) ltac:(lia) (eq_sym Hch) H13 H14)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = app output_l_2 (4 :: nil)).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 0).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with (app output_l_2 (4 :: nil)) by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 0 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength output_l_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (4 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Hch : Znth i l 0 = 111).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 111 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 111 output_l_2 0 ltac:(lia) ltac:(lia) (eq_sym Hch) H13 H14)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 1).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 1 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Hch : Znth i l 0 = 46).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 46 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 46 output_l_2 0 ltac:(lia) ltac:(lia) (eq_sym Hch) H15 H16)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 3).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 3 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Hch : Znth i l 0 = 124).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 124 output_l_2 1 ltac:(lia) ltac:(lia) (eq_sym Hch) H15 H16)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 2).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 2 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Hch : Znth i l 0 = 124).
  { match goal with
    | H : Znth i (l ++ 0 :: nil) 0 = 124 |- _ =>
        rewrite <- H; rewrite app_Znth1 by lia; reflexivity
    end. }
  pose proof (music_prefix_step_helper i l 124 output_l_2 3 ltac:(lia) ltac:(lia) (eq_sym Hch) H16 H17)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. reflexivity. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 4).
  { rewrite Hstate_next. reflexivity. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 4 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1 by lia; reflexivity).
  rewrite Happ in *.
  pose proof (music_prefix_step_helper i l (Znth i l 0) output_l_2 3 ltac:(lia) ltac:(lia) eq_refl H16 H17)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|reflexivity]. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 5).
  { rewrite Hstate_next. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|].
    destruct (Z.eqb_spec (Znth i l 0) 124); [lia|reflexivity]. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 5 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1 by lia; reflexivity).
  rewrite Happ in *.
  pose proof (music_prefix_step_helper i l (Znth i l 0) output_l_2 1 ltac:(lia) ltac:(lia) eq_refl H16 H17)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|reflexivity]. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 5).
  { rewrite Hstate_next. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|].
    destruct (Z.eqb_spec (Znth i l 0) 124); [lia|reflexivity]. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 5 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  subst state. Exists output_l_2.
  assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1 by lia; reflexivity).
  rewrite Happ in *.
  pose proof (music_prefix_step_helper i l (Znth i l 0) output_l_2 0 ltac:(lia) ltac:(lia) eq_refl H17 H18)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|reflexivity]. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 5).
  { rewrite Hstate_next. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|].
    destruct (Z.eqb_spec (Znth i l 0) 111); [lia|].
    destruct (Z.eqb_spec (Znth i l 0) 46); [lia|reflexivity]. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 5 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Proof.
  pre_process.
  assert (music_scan_aux_app_helper : forall xs ys out0 st0,
    music_scan_aux (app xs ys) out0 st0 =
    music_scan_aux ys (fst (music_scan_aux xs out0 st0))
      (snd (music_scan_aux xs out0 st0))).
  { induction xs as [| ch xs IH]; intros; simpl; auto. }
  assert (music_prefix_step_helper : forall i0 input ch out0 st0,
    0 <= i0 ->
    i0 < Zlength input ->
    ch = Znth i0 input 0 ->
    out0 = music_prefix_output i0 input ->
    st0 = music_prefix_state i0 input ->
    music_prefix_output (i0 + 1) input = music_step_output out0 st0 ch /\
    music_prefix_state (i0 + 1) input = note_state_step st0 ch).
  { intros i0 input ch out0 st0 Hi Hlt Hch Hout Hst.
    subst ch out0 st0.
    unfold music_prefix_output, music_prefix_state.
    rewrite (sublist_split 0 (i0 + 1) i0 input) by lia.
    rewrite (sublist_single 0 i0 input) by lia.
    rewrite music_scan_aux_app_helper.
    simpl.
    split; reflexivity. }
  Exists output_l_2.
  assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (rewrite app_Znth1 by lia; reflexivity).
  rewrite Happ in *.
  pose proof (music_prefix_step_helper i l (Znth i l 0) output_l_2 state ltac:(lia) ltac:(lia) eq_refl H15 H16)
    as [Hout_next Hstate_next].
  assert (Hout_simpl : music_prefix_output (i + 1) l = output_l_2).
  { rewrite Hout_next. unfold music_step_output.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|reflexivity]. }
  assert (Hstate_simpl : music_prefix_state (i + 1) l = 5).
  { rewrite Hstate_next. unfold note_state_step.
    destruct (Z.eqb_spec (Znth i l 0) 32); [lia|].
    destruct (Z.eqb_spec state 0); [lia|].
    destruct (Z.eqb_spec state 1); [lia|].
    destruct (Z.eqb_spec state 3); [lia|reflexivity]. }
  replace (music_prefix_output (i + 1) l) with output_l_2 by (symmetry; exact Hout_simpl).
  replace (music_prefix_state (i + 1) l) with 5 by (symmetry; exact Hstate_simpl).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_1 : p017_parse_music_entail_wit_3_1.
Proof.
  pre_process.
  assert (music_output_at_len_helper : forall input out0 st0,
    out0 = music_prefix_output (Zlength input) input ->
    st0 = music_prefix_state (Zlength input) input ->
    music_output input = music_final_output out0 st0).
  { intros input out0 st0 Hout Hst.
    subst out0 st0.
    unfold music_output, music_prefix_output, music_prefix_state.
    rewrite (sublist_self input (Zlength input)) by reflexivity.
    reflexivity. }
  subst state.
  assert (i = len) by lia. subst i.
  Exists (app output_l_2 (4 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl.
  assert (HoutZ : output_l_2 = music_prefix_output (Zlength l) l) by (rewrite H4; exact H12).
  assert (HstZ : 1 = music_prefix_state (Zlength l) l) by (rewrite H4; exact H13).
  assert (Hspec : problem_17_spec l (app output_l_2 (4 :: nil))).
  { unfold problem_17_spec.
    rewrite (music_output_at_len_helper l output_l_2 1 HoutZ HstZ).
    reflexivity. }
  assert (Hfinal : music_final_output (music_prefix_output len l) (music_prefix_state len l) =
                   app output_l_2 (4 :: nil)).
  { rewrite <- H12, <- H13. reflexivity. }
  replace (music_final_output (music_prefix_output len l) (music_prefix_state len l))
    with (app output_l_2 (4 :: nil)) by (symmetry; exact Hfinal).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength output_l_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (4 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_2 : p017_parse_music_entail_wit_3_2.
Proof.
  pre_process.
  assert (music_output_at_len_helper : forall input out0 st0,
    out0 = music_prefix_output (Zlength input) input ->
    st0 = music_prefix_state (Zlength input) input ->
    music_output input = music_final_output out0 st0).
  { intros input out0 st0 Hout Hst.
    subst out0 st0.
    unfold music_output, music_prefix_output, music_prefix_state.
    rewrite (sublist_self input (Zlength input)) by reflexivity.
    reflexivity. }
  subst state.
  assert (i = len) by lia. subst i.
  Exists (app output_l_2 (2 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl.
  assert (HoutZ : output_l_2 = music_prefix_output (Zlength l) l) by (rewrite H5; exact H13).
  assert (HstZ : 2 = music_prefix_state (Zlength l) l) by (rewrite H5; exact H14).
  assert (Hspec : problem_17_spec l (app output_l_2 (2 :: nil))).
  { unfold problem_17_spec.
    rewrite (music_output_at_len_helper l output_l_2 2 HoutZ HstZ).
    reflexivity. }
  assert (Hfinal : music_final_output (music_prefix_output len l) (music_prefix_state len l) =
                   app output_l_2 (2 :: nil)).
  { rewrite <- H13, <- H14. reflexivity. }
  replace (music_final_output (music_prefix_output len l) (music_prefix_state len l))
    with (app output_l_2 (2 :: nil)) by (symmetry; exact Hfinal).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength output_l_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (2 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_3 : p017_parse_music_entail_wit_3_3.
Proof.
  pre_process.
  assert (music_output_at_len_helper : forall input out0 st0,
    out0 = music_prefix_output (Zlength input) input ->
    st0 = music_prefix_state (Zlength input) input ->
    music_output input = music_final_output out0 st0).
  { intros input out0 st0 Hout Hst.
    subst out0 st0.
    unfold music_output, music_prefix_output, music_prefix_state.
    rewrite (sublist_self input (Zlength input)) by reflexivity.
    reflexivity. }
  subst state.
  assert (i = len) by lia. subst i.
  Exists (app output_l_2 (1 :: nil)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl.
  assert (HoutZ : output_l_2 = music_prefix_output (Zlength l) l) by (rewrite H6; exact H14).
  assert (HstZ : 4 = music_prefix_state (Zlength l) l) by (rewrite H6; exact H15).
  assert (Hspec : problem_17_spec l (app output_l_2 (1 :: nil))).
  { unfold problem_17_spec.
    rewrite (music_output_at_len_helper l output_l_2 4 HoutZ HstZ).
    reflexivity. }
  assert (Hfinal : music_final_output (music_prefix_output len l) (music_prefix_state len l) =
                   app output_l_2 (1 :: nil)).
  { rewrite <- H14, <- H15. reflexivity. }
  replace (music_final_output (music_prefix_output len l) (music_prefix_state len l))
    with (app output_l_2 (1 :: nil)) by (symmetry; exact Hfinal).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength output_l_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength output_l_2 + 1) (app output_l_2 (1 :: nil))).
    cancel (IntArray.undef_seg data (Zlength output_l_2 + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 

Lemma proof_of_p017_parse_music_entail_wit_3_4 : p017_parse_music_entail_wit_3_4.
Proof.
  pre_process.
  assert (music_output_at_len_helper : forall input out0 st0,
    out0 = music_prefix_output (Zlength input) input ->
    st0 = music_prefix_state (Zlength input) input ->
    music_output input = music_final_output out0 st0).
  { intros input out0 st0 Hout Hst.
    subst out0 st0.
    unfold music_output, music_prefix_output, music_prefix_state.
    rewrite (sublist_self input (Zlength input)) by reflexivity.
    reflexivity. }
  assert (i = len) by lia. subst i.
  Exists output_l_2.
  assert (HoutZ : output_l_2 = music_prefix_output (Zlength l) l) by (rewrite H5; exact H13).
  assert (HstZ : state = music_prefix_state (Zlength l) l) by (rewrite H5; exact H14).
  assert (Hfinal_state : music_final_output output_l_2 state = output_l_2).
  { unfold music_final_output.
    destruct (Z.eqb_spec state 1); [lia|].
    destruct (Z.eqb_spec state 2); [lia|].
    destruct (Z.eqb_spec state 4); [lia|reflexivity]. }
  assert (Hspec : problem_17_spec l output_l_2).
  { unfold problem_17_spec.
    rewrite (music_output_at_len_helper l output_l_2 state HoutZ HstZ).
    symmetry; exact Hfinal_state. }
  assert (Hfinal : music_final_output (music_prefix_output len l) (music_prefix_state len l) =
                   output_l_2).
  { rewrite <- H13, <- H14. exact Hfinal_state. }
  replace (music_final_output (music_prefix_output len l) (music_prefix_state len l))
    with output_l_2 by (symmetry; exact Hfinal).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (l ++ 0 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed. 
