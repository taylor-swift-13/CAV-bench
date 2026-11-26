Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p017_parse_music.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma firstn_succ_nth : forall (n : nat) (l : list Z),
  (n < List.length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l 0 :: nil).
Proof.
  induction n; intros l H.
  - destruct l; simpl in *; try lia. reflexivity.
  - destruct l; simpl in *; try lia.
    f_equal. apply IHn. lia.
Qed.

Lemma sublist_0_nil : forall (l : list Z),
  sublist 0 0 l = nil.
Proof.
  intros. unfold sublist. replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl. reflexivity.
Qed.

Lemma sublist_0_Zlength : forall (l : list Z),
  sublist 0 (Zlength l) l = l.
Proof.
  intros. unfold sublist.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  simpl. apply firstn_all.
Qed.

Lemma sublist_0_succ_cons : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros i l [Hi0 Hi1].
  unfold sublist, Znth.
  assert (Hzn: Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia. lia. }
  rewrite Hzn.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl.
  apply firstn_succ_nth.
  apply Nat2Z.inj_lt.
  rewrite Z2Nat.id by lia.
  rewrite <- Zlength_correct.
  exact Hi1.
Qed.

Lemma Znth_app1_cons : forall (i : Z) (l : list Z) (a : Z),
  0 <= i < Zlength l ->
  Znth i (l ++ (a :: nil)) 0 = Znth i l 0.
Proof.
  intros. apply app_Znth1. lia.
Qed.

Lemma music_scan_aux_app : forall (l1 l2 : list Z) (out : list Z) (state : Z),
  music_scan_aux (l1 ++ l2) out state =
  music_scan_aux l2 (fst (music_scan_aux l1 out state)) (snd (music_scan_aux l1 out state)).
Proof.
  intros l1. induction l1; intros l2 out state; simpl.
  - reflexivity.
  - apply IHl1.
Qed.

Lemma music_prefix_state_0 : forall (l : list Z),
  music_prefix_state 0 l = 0.
Proof.
  intros. unfold music_prefix_state.
  rewrite sublist_0_nil. reflexivity.
Qed.

Lemma music_prefix_output_0 : forall (l : list Z),
  music_prefix_output 0 l = nil.
Proof.
  intros. unfold music_prefix_output.
  rewrite sublist_0_nil. reflexivity.
Qed.

Lemma music_prefix_state_step : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  music_prefix_state (i + 1) l = note_state_step (music_prefix_state i l) (Znth i l 0).
Proof.
  intros i l Hi.
  unfold music_prefix_state.
  rewrite (sublist_0_succ_cons _ _ Hi).
  rewrite music_scan_aux_app.
  simpl. reflexivity.
Qed.

Lemma music_prefix_output_step : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  music_prefix_output (i + 1) l = music_step_output (music_prefix_output i l) (music_prefix_state i l) (Znth i l 0).
Proof.
  intros i l Hi.
  unfold music_prefix_output.
  rewrite (sublist_0_succ_cons _ _ Hi).
  rewrite music_scan_aux_app.
  simpl. reflexivity.
Qed.

Lemma music_output_eq : forall (l : list Z),
  music_output l = music_final_output (music_prefix_output (Zlength l) l) (music_prefix_state (Zlength l) l).
Proof.
  intros. unfold music_output, music_prefix_output, music_prefix_state.
  rewrite sublist_0_Zlength. reflexivity.
Qed.
