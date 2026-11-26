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
From SimpleC.EE.CAV.verify_20260719_13341231908_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p017_parse_music.
Local Open Scope sac.

(* ===== core helper lemmas ===== *)

Lemma music_scan_aux_app : forall (a b: list Z) (out: list Z) (state: Z),
  music_scan_aux (a ++ b) out state =
    match music_scan_aux a out state with
    | (out', state') => music_scan_aux b out' state'
    end.
Proof.
  induction a as [|h t IH]; intros b out state.
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma znth_app_l0 : forall (i: Z) (l: list Z),
  0 <= i < Zlength l -> Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros i l Hi. rewrite app_Znth1 by lia. reflexivity.
Qed.

Lemma music_prefix_step : forall (i: Z) (l: list Z),
  0 <= i < Zlength l ->
  music_prefix_state (i + 1) l = note_state_step (music_prefix_state i l) (Znth i l 0) /\
  music_prefix_output (i + 1) l = music_step_output (music_prefix_output i l) (music_prefix_state i l) (Znth i l 0).
Proof.
  intros i l Hi.
  unfold music_prefix_state, music_prefix_output.
  assert (Hsplit : sublist 0 (i + 1) l = app (sublist 0 i l) (sublist i (i + 1) l)).
  { apply (sublist_split 0 (i + 1) i l); split; lia. }
  assert (Hsingle : sublist i (i + 1) l = cons (Znth i l 0) nil).
  { apply sublist_single. lia. }
  rewrite Hsplit, Hsingle.
  rewrite music_scan_aux_app.
  destruct (music_scan_aux (sublist 0 i l) (@nil Z) 0) as [o s] eqn:E.
  simpl. split; reflexivity.
Qed.

Lemma music_prefix_base : forall (l: list Z),
  music_prefix_state 0 l = 0 /\ music_prefix_output 0 l = nil.
Proof.
  intros l. unfold music_prefix_state, music_prefix_output.
  assert (Hs : sublist 0 0 l = nil).
  { apply Zlength_nil_inv. rewrite Zlength_sublist'. simpl. lia. }
  rewrite Hs. simpl. split; reflexivity.
Qed.

Lemma music_output_complete : forall (l: list Z),
  music_output l = music_final_output (music_prefix_output (Zlength l) l) (music_prefix_state (Zlength l) l).
Proof.
  intros l.
  unfold music_output, music_prefix_output, music_prefix_state.
  rewrite (sublist_self l (Zlength l)) by reflexivity.
  destruct (music_scan_aux l (@nil Z) 0) as [o s]; simpl; reflexivity.
Qed.

(* ===== note_state_step case lemmas ===== *)

Lemma nss_space : forall state, note_state_step state 32 = 0.
Proof. intros. unfold note_state_step. cbn. reflexivity. Qed.

Lemma nss_0_111 : note_state_step 0 111 = 1.
Proof. unfold note_state_step. cbn. reflexivity. Qed.

Lemma nss_0_46 : note_state_step 0 46 = 3.
Proof. unfold note_state_step. cbn. reflexivity. Qed.

Lemma nss_1_124 : note_state_step 1 124 = 2.
Proof. unfold note_state_step. cbn. reflexivity. Qed.

Lemma nss_3_124 : note_state_step 3 124 = 4.
Proof. unfold note_state_step. cbn. reflexivity. Qed.

Lemma nss_3_not124 : forall c, c <> 32 -> c <> 124 -> note_state_step 3 c = 5.
Proof.
  intros c H32 H124. unfold note_state_step.
  rewrite (proj2 (Z.eqb_neq c 32) H32), (proj2 (Z.eqb_neq c 124) H124). cbn. reflexivity.
Qed.

Lemma nss_1_not124 : forall c, c <> 32 -> c <> 124 -> note_state_step 1 c = 5.
Proof.
  intros c H32 H124. unfold note_state_step.
  rewrite (proj2 (Z.eqb_neq c 32) H32), (proj2 (Z.eqb_neq c 124) H124). cbn. reflexivity.
Qed.

Lemma nss_0_not111_46 : forall c, c <> 32 -> c <> 111 -> c <> 46 -> note_state_step 0 c = 5.
Proof.
  intros c H32 H111 H46. unfold note_state_step.
  rewrite (proj2 (Z.eqb_neq c 32) H32), (proj2 (Z.eqb_neq c 111) H111), (proj2 (Z.eqb_neq c 46) H46).
  cbn. reflexivity.
Qed.

Lemma nss_other : forall state c, state <> 0 -> state <> 1 -> state <> 3 -> c <> 32 -> note_state_step state c = 5.
Proof.
  intros state c H0 H1 H3 H32. unfold note_state_step.
  rewrite (proj2 (Z.eqb_neq c 32) H32), (proj2 (Z.eqb_neq state 0) H0),
          (proj2 (Z.eqb_neq state 1) H1), (proj2 (Z.eqb_neq state 3) H3).
  cbn. reflexivity.
Qed.

(* ===== music_final_output / music_step_output case lemmas ===== *)

Lemma mfo_1 : forall out, music_final_output out 1 = app out (cons 4 nil).
Proof. intros. unfold music_final_output. cbn. reflexivity. Qed.

Lemma mfo_2 : forall out, music_final_output out 2 = app out (cons 2 nil).
Proof. intros. unfold music_final_output. cbn. reflexivity. Qed.

Lemma mfo_4 : forall out, music_final_output out 4 = app out (cons 1 nil).
Proof. intros. unfold music_final_output. cbn. reflexivity. Qed.

Lemma mfo_other : forall out state, state <> 1 -> state <> 2 -> state <> 4 -> music_final_output out state = out.
Proof.
  intros out state H1 H2 H4. unfold music_final_output.
  rewrite (proj2 (Z.eqb_neq state 1) H1), (proj2 (Z.eqb_neq state 2) H2), (proj2 (Z.eqb_neq state 4) H4).
  cbn. reflexivity.
Qed.

Lemma mso_nonspace : forall out state c, c <> 32 -> music_step_output out state c = out.
Proof.
  intros out state c H32. unfold music_step_output.
  rewrite (proj2 (Z.eqb_neq c 32) H32). cbn. reflexivity.
Qed.

Lemma mso_space : forall out state, music_step_output out state 32 = music_final_output out state.
Proof. intros. unfold music_step_output. cbn. reflexivity. Qed.

(* ===== per-branch step lemmas (state / output) ===== *)
(* Each branch proves: <k> = music_prefix_state (i+1) l  and  <witness> = music_prefix_output (i+1) l *)

Lemma s_2_1 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  0 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hzl, nss_space. reflexivity.
Qed.

Lemma o_2_1 : forall l state i prefix_out_2 len,
  state <> 1 -> state <> 2 -> state <> 4 ->
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn1 Hn2 Hn4 Hc Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, Hzl, mso_space, (mfo_other prefix_out_2 state Hn1 Hn2 Hn4).
  reflexivity.
Qed.

Lemma s_2_2 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  0 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hzl, nss_space. reflexivity.
Qed.

Lemma o_2_2 : forall l state i prefix_out_2 len,
  state = 4 ->
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  app prefix_out_2 (cons 1 nil) = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hs4 Hc Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, Hzl, mso_space, Hs4, (mfo_4 prefix_out_2). reflexivity.
Qed.

Lemma s_2_3 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  0 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hzl, nss_space. reflexivity.
Qed.

Lemma o_2_3 : forall l state i prefix_out_2 len,
  state = 2 ->
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  app prefix_out_2 (cons 2 nil) = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hs2 Hc Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, Hzl, mso_space, Hs2, (mfo_2 prefix_out_2). reflexivity.
Qed.

Lemma s_2_4 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  0 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hzl, nss_space. reflexivity.
Qed.

Lemma o_2_4 : forall l state i prefix_out_2 len,
  state = 1 ->
  Znth i (app l (cons 0 nil)) 0 = 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  app prefix_out_2 (cons 4 nil) = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hs1 Hc Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 32) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, Hzl, mso_space, Hs1, (mfo_1 prefix_out_2). reflexivity.
Qed.

Lemma s_2_5 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 111 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 0 ->
  1 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate Hs0.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 111) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs0, Hzl, nss_0_111. reflexivity.
Qed.

Lemma o_2_5 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_6 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 46 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 0 ->
  3 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate Hs0.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 46) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs0, Hzl, nss_0_46. reflexivity.
Qed.

Lemma o_2_6 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_7 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 124 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 1 ->
  2 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate Hs1.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 124) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs1, Hzl, nss_1_124. reflexivity.
Qed.

Lemma o_2_7 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_8 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 = 124 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 3 ->
  4 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hc Hi Hilt Hlen Hstate Hs3.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hzl : Znth i l 0 = 124) by (rewrite <- Hc; symmetry; apply znth_app_l0; exact Hizl).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs3, Hzl, nss_3_124. reflexivity.
Qed.

Lemma o_2_8 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_9 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 <> 124 ->
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 3 ->
  5 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hn124 Hn32 Hi Hilt Hlen Hstate Hs3.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  assert (Hz124 : Znth i l 0 <> 124) by (rewrite (znth_app_l0 i l Hizl) in Hn124; exact Hn124).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs3, (nss_3_not124 (Znth i l 0) Hz32 Hz124). reflexivity.
Qed.

Lemma o_2_9 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_10 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 <> 124 ->
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 1 ->
  5 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hn124 Hn32 Hi Hilt Hlen Hstate Hs1.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  assert (Hz124 : Znth i l 0 <> 124) by (rewrite (znth_app_l0 i l Hizl) in Hn124; exact Hn124).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs1, (nss_1_not124 (Znth i l 0) Hz32 Hz124). reflexivity.
Qed.

Lemma o_2_10 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_11 : forall l state i len,
  Znth i (app l (cons 0 nil)) 0 <> 46 ->
  Znth i (app l (cons 0 nil)) 0 <> 111 ->
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l -> state = 0 ->
  5 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hn46 Hn111 Hn32 Hi Hilt Hlen Hstate Hs0.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  assert (Hz111 : Znth i l 0 <> 111) by (rewrite (znth_app_l0 i l Hizl) in Hn111; exact Hn111).
  assert (Hz46 : Znth i l 0 <> 46) by (rewrite (znth_app_l0 i l Hizl) in Hn46; exact Hn46).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, Hs0, (nss_0_not111_46 (Znth i l 0) Hz32 Hz111 Hz46). reflexivity.
Qed.

Lemma o_2_11 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

Lemma s_2_12 : forall l state i len,
  state <> 0 -> state <> 1 -> state <> 3 ->
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  5 = music_prefix_state (i + 1) l.
Proof.
  intros l state i len Hn0 Hn1 Hn3 Hn32 Hi Hilt Hlen Hstate.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Hs, <- Hstate, (nss_other state (Znth i l 0) Hn0 Hn1 Hn3 Hz32). reflexivity.
Qed.

Lemma o_2_12 : forall l state i prefix_out_2 len,
  Znth i (app l (cons 0 nil)) 0 <> 32 ->
  0 <= i -> i < len -> Zlength l = len ->
  state = music_prefix_state i l ->
  prefix_out_2 = music_prefix_output i l ->
  prefix_out_2 = music_prefix_output (i + 1) l.
Proof.
  intros l state i prefix_out_2 len Hn32 Hi Hilt Hlen Hstate Hpout.
  assert (Hizl : 0 <= i < Zlength l) by (split; [exact Hi | rewrite Hlen; exact Hilt]).
  assert (Hz32 : Znth i l 0 <> 32) by (rewrite (znth_app_l0 i l Hizl) in Hn32; exact Hn32).
  destruct (music_prefix_step i l Hizl) as [Hs Ho].
  rewrite Ho, <- Hpout, <- Hstate, (mso_nonspace prefix_out_2 state (Znth i l 0) Hz32). reflexivity.
Qed.

(* ===== return helper lemmas: music_output l = <output_l> ===== *)

Lemma ret_1 : forall l i len state prefix_out,
  i >= len -> i <= len -> Zlength l = len ->
  state = 1 ->
  state = music_prefix_state i l -> prefix_out = music_prefix_output i l ->
  music_output l = app prefix_out (cons 4 nil).
Proof.
  intros l i len state prefix_out Hge Hle Hlen Hs1 Hstate Hpout.
  assert (Hilen : i = Zlength l) by lia.
  rewrite music_output_complete, <- Hilen, <- Hpout, <- Hstate, Hs1.
  apply mfo_1.
Qed.

Lemma ret_2 : forall l i len state prefix_out,
  i >= len -> i <= len -> Zlength l = len ->
  state = 2 ->
  state = music_prefix_state i l -> prefix_out = music_prefix_output i l ->
  music_output l = app prefix_out (cons 2 nil).
Proof.
  intros l i len state prefix_out Hge Hle Hlen Hs2 Hstate Hpout.
  assert (Hilen : i = Zlength l) by lia.
  rewrite music_output_complete, <- Hilen, <- Hpout, <- Hstate, Hs2.
  apply mfo_2.
Qed.

Lemma ret_3 : forall l i len state prefix_out,
  i >= len -> i <= len -> Zlength l = len ->
  state = 4 ->
  state = music_prefix_state i l -> prefix_out = music_prefix_output i l ->
  music_output l = app prefix_out (cons 1 nil).
Proof.
  intros l i len state prefix_out Hge Hle Hlen Hs4 Hstate Hpout.
  assert (Hilen : i = Zlength l) by lia.
  rewrite music_output_complete, <- Hilen, <- Hpout, <- Hstate, Hs4.
  apply mfo_4.
Qed.

Lemma ret_4 : forall l i len state prefix_out,
  i >= len -> i <= len -> Zlength l = len ->
  state <> 1 -> state <> 2 -> state <> 4 ->
  state = music_prefix_state i l -> prefix_out = music_prefix_output i l ->
  music_output l = prefix_out.
Proof.
  intros l i len state prefix_out Hge Hle Hlen Hn1 Hn2 Hn4 Hstate Hpout.
  assert (Hilen : i = Zlength l) by lia.
  rewrite music_output_complete, <- Hilen, <- Hpout, <- Hstate.
  apply mfo_other; assumption.
Qed.

(* ===== witness proofs ===== *)

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process.
  Exists nil. Exists 0.
  sep_apply IntArray.undef_full_to_undef_seg.
  split_pure_spatial.
  - subst. entailer!. rewrite IntArray.seg_empty. entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite (proj1 (music_prefix_base l)). reflexivity.
    + dump_pre_spatial. cbn. reflexivity.
    + dump_pre_spatial. rewrite (proj2 (music_prefix_base l)). reflexivity.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_1; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_1; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app prefix_out_2 (cons 1 nil)). Exists (sz_2 + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_2; eassumption.
    + dump_pre_spatial. rewrite Zlength_app. cbn. lia.
    + dump_pre_spatial. eapply o_2_2; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Proof.
  pre_process.
  Exists (app prefix_out_2 (cons 2 nil)). Exists (sz_2 + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_3; eassumption.
    + dump_pre_spatial. rewrite Zlength_app. cbn. lia.
    + dump_pre_spatial. eapply o_2_3; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Proof.
  pre_process.
  Exists (app prefix_out_2 (cons 4 nil)). Exists (sz_2 + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_4; eassumption.
    + dump_pre_spatial. rewrite Zlength_app. cbn. lia.
    + dump_pre_spatial. eapply o_2_4; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_5; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_5; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_6; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_6; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_7; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_7; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_8; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_8; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_9; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_9; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_10; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_10; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply s_2_11; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_11; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Proof.
  pre_process.
  Exists prefix_out_2. Exists sz_2.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply (s_2_12 l state i len); eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eapply o_2_12; eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
Qed.

Lemma proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Proof.
  pre_process.
  Exists data_2. Exists (app prefix_out (cons 4 nil)). Exists (sz + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. rewrite Zlength_app. cbn. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold problem_17_spec. symmetry. eapply ret_1; eassumption.
Qed.

Lemma proof_of_p017_parse_music_return_wit_2 : p017_parse_music_return_wit_2.
Proof.
  pre_process.
  Exists data_2. Exists (app prefix_out (cons 2 nil)). Exists (sz + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. rewrite Zlength_app. cbn. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold problem_17_spec. symmetry. eapply ret_2; eassumption.
Qed.

Lemma proof_of_p017_parse_music_return_wit_3 : p017_parse_music_return_wit_3.
Proof.
  pre_process.
  Exists data_2. Exists (app prefix_out (cons 1 nil)). Exists (sz + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. rewrite Zlength_app. cbn. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold problem_17_spec. symmetry. eapply ret_3; eassumption.
Qed.

Lemma proof_of_p017_parse_music_return_wit_4 : p017_parse_music_return_wit_4.
Proof.
  pre_process.
  Exists data_2. Exists prefix_out. Exists sz.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold problem_17_spec. symmetry. eapply ret_4; eassumption.
Qed.
