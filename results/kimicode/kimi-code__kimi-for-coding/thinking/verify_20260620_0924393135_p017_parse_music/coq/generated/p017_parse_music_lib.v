Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p017_parse_music.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma music_scan_aux_app_last :
  forall (chars out : list Z) (state ch : Z),
    music_scan_aux (chars ++ [ch]) out state =
    music_scan_aux [ch] (fst (music_scan_aux chars out state))
                       (snd (music_scan_aux chars out state)).
Proof.
  induction chars as [| c chars IH]; intros out state ch.
  - simpl. auto.
  - simpl. rewrite IH. simpl.
    destruct (music_scan_aux chars (music_step_output out state c) (note_state_step state c)) as [out' state'].
    auto.
Qed.

Lemma music_prefix_state_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    music_prefix_state (i + 1) l =
    note_state_step (music_prefix_state i l) (Znth i l 0).
Proof.
  intros l i Hi.
  unfold music_prefix_state.
  rewrite (sublist_split 0 (i + 1) i l); try (split; lia).
  rewrite (sublist_single 0 i l); try lia.
  rewrite music_scan_aux_app_last.
  simpl. auto.
Qed.

Lemma music_prefix_output_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    music_prefix_output (i + 1) l =
    music_step_output (music_prefix_output i l) (music_prefix_state i l) (Znth i l 0).
Proof.
  intros l i Hi.
  unfold music_prefix_output.
  rewrite (sublist_split 0 (i + 1) i l); try (split; lia).
  rewrite (sublist_single 0 i l); try lia.
  rewrite music_scan_aux_app_last.
  simpl. auto.
Qed.

Lemma music_output_prefix :
  forall (l : list Z),
    music_output l = music_final_output (music_prefix_output (Zlength l) l)
                                        (music_prefix_state (Zlength l) l).
Proof.
  intros l.
  unfold music_output, music_prefix_output, music_prefix_state.
  rewrite sublist_self by lia.
  auto.
Qed.

Lemma Znth_app_l_no_zero :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l -> Znth i (l ++ 0 :: nil) 0 = Znth i l 0.
Proof.
  intros l i Hi.
  rewrite (app_Znth1 0 l (0 :: nil) i); try lia.
Qed.

Lemma note_state_step_space :
  forall (state : Z), note_state_step state 32 = 0.
Proof.
  intros state. unfold note_state_step. reflexivity.
Qed.

Lemma note_state_step_0_o :
  note_state_step 0 111 = 1.
Proof.
  unfold note_state_step. reflexivity.
Qed.

Lemma note_state_step_0_dot :
  note_state_step 0 46 = 3.
Proof.
  unfold note_state_step. reflexivity.
Qed.

Lemma note_state_step_1_pipe :
  note_state_step 1 124 = 2.
Proof.
  unfold note_state_step. reflexivity.
Qed.

Lemma note_state_step_3_pipe :
  note_state_step 3 124 = 4.
Proof.
  unfold note_state_step. reflexivity.
Qed.

Lemma note_state_step_other_5 :
  forall (state ch : Z),
    ch <> 32 ->
    ~ (state = 0 /\ (ch = 111 \/ ch = 46)) ->
    ~ (state = 1 /\ ch = 124) ->
    ~ (state = 3 /\ ch = 124) ->
    note_state_step state ch = 5.
Proof.
  intros state ch H32 H0 H1 H3.
  unfold note_state_step.
  destruct (Z.eqb_spec ch 32); [lia |].
  destruct (Z.eqb_spec state 0).
  - destruct (Z.eqb_spec ch 111).
    + exfalso. apply H0. split; auto.
    + destruct (Z.eqb_spec ch 46).
      * exfalso. apply H0. split; auto.
      * reflexivity.
  - destruct (Z.eqb_spec state 1).
    + destruct (Z.eqb_spec ch 124).
      * exfalso. apply H1. split; auto.
      * reflexivity.
    + destruct (Z.eqb_spec state 3).
      * destruct (Z.eqb_spec ch 124).
        -- exfalso. apply H3. split; auto.
        -- reflexivity.
      * reflexivity.
Qed.

Lemma music_step_output_space :
  forall (out : list Z) (state : Z),
    music_step_output out state 32 = music_final_output out state.
Proof.
  intros out state. unfold music_step_output. reflexivity.
Qed.

Lemma music_step_output_not_space :
  forall (out : list Z) (state ch : Z),
    ch <> 32 -> music_step_output out state ch = out.
Proof.
  intros out state ch H. unfold music_step_output.
  destruct (Z.eqb_spec ch 32); [lia | reflexivity].
Qed.

Lemma music_final_output_1 :
  forall (out : list Z), music_final_output out 1 = out ++ [4].
Proof.
  intros out. unfold music_final_output. reflexivity.
Qed.

Lemma music_final_output_2 :
  forall (out : list Z), music_final_output out 2 = out ++ [2].
Proof.
  intros out. unfold music_final_output. reflexivity.
Qed.

Lemma music_final_output_4 :
  forall (out : list Z), music_final_output out 4 = out ++ [1].
Proof.
  intros out. unfold music_final_output. reflexivity.
Qed.

Lemma music_final_output_other :
  forall (out : list Z) (state : Z),
    state <> 1 -> state <> 2 -> state <> 4 ->
    music_final_output out state = out.
Proof.
  intros out state H1 H2 H4. unfold music_final_output.
  destruct (Z.eqb_spec state 1); [lia |].
  destruct (Z.eqb_spec state 2); [lia |].
  destruct (Z.eqb_spec state 4); [lia |].
  reflexivity.
Qed.
