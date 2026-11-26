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
From SimpleC.EE.CAV.verify_20260711_2320254394_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p017_parse_music.
Local Open Scope sac.

(* ================================================================= *)
(* Mathematical helper lemmas about the music scanning specification. *)
(* These describe genuine mathematical properties of the scan; they    *)
(* are not algorithm mirrors of the C loop.                            *)
(* ================================================================= *)

Lemma music_scan_aux_app : forall xs ys out st,
  music_scan_aux (xs ++ ys) out st =
  music_scan_aux ys (fst (music_scan_aux xs out st)) (snd (music_scan_aux xs out st)).
Proof.
  induction xs as [| ch xs IH]; intros ys out st.
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma music_prefix_output_0 : forall l, music_prefix_output 0 l = nil.
Proof. intros l. unfold music_prefix_output. change (sublist 0 0 l) with (@nil Z). reflexivity. Qed.

Lemma music_prefix_state_0 : forall l, music_prefix_state 0 l = 0.
Proof. intros l. unfold music_prefix_state. change (sublist 0 0 l) with (@nil Z). reflexivity. Qed.

Lemma music_prefix_step : forall i l,
  0 <= i < Zlength l ->
  music_prefix_output (i + 1) l =
    music_step_output (music_prefix_output i l) (music_prefix_state i l) (Znth i l 0)
  /\ music_prefix_state (i + 1) l =
    note_state_step (music_prefix_state i l) (Znth i l 0).
Proof.
  intros i l Hi. unfold music_prefix_output, music_prefix_state.
  assert (Hsub : sublist 0 (i + 1) l = app (sublist 0 i l) (cons (Znth i l 0) nil)).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia. reflexivity. }
  rewrite Hsub. rewrite music_scan_aux_app. simpl. split; reflexivity.
Qed.

Lemma music_output_eq : forall l,
  music_output l =
    music_final_output (music_prefix_output (Zlength l) l) (music_prefix_state (Zlength l) l).
Proof.
  intros l. unfold music_output, music_prefix_output, music_prefix_state.
  rewrite (sublist_self l (Zlength l)) by reflexivity. reflexivity.
Qed.

Lemma music_prefix_output_nonspace : forall i l,
  0 <= i < Zlength l -> Znth i l 0 <> 32 ->
  music_prefix_output (i + 1) l = music_prefix_output i l.
Proof.
  intros i l Hi Hne. destruct (music_prefix_step i l Hi) as [Hout _].
  rewrite Hout. unfold music_step_output. rewrite (proj2 (Z.eqb_neq _ _) Hne). reflexivity.
Qed.

Lemma music_prefix_output_space : forall i l,
  0 <= i < Zlength l -> Znth i l 0 = 32 ->
  music_prefix_output (i + 1) l = music_final_output (music_prefix_output i l) (music_prefix_state i l).
Proof.
  intros i l Hi Heq. destruct (music_prefix_step i l Hi) as [Hout _].
  rewrite Hout. unfold music_step_output. rewrite Heq. reflexivity.
Qed.

Lemma music_prefix_state_step : forall i l,
  0 <= i < Zlength l ->
  music_prefix_state (i + 1) l = note_state_step (music_prefix_state i l) (Znth i l 0).
Proof. intros i l Hi. destruct (music_prefix_step i l Hi) as [_ Hst]. exact Hst. Qed.

Lemma nss_space : forall s, note_state_step s 32 = 0. Proof. reflexivity. Qed.
Lemma mfo_1 : forall out, music_final_output out 1 = app out (cons 4 nil). Proof. reflexivity. Qed.
Lemma mfo_2 : forall out, music_final_output out 2 = app out (cons 2 nil). Proof. reflexivity. Qed.
Lemma mfo_4 : forall out, music_final_output out 4 = app out (cons 1 nil). Proof. reflexivity. Qed.
Lemma mfo_other : forall out s, s <> 1 -> s <> 2 -> s <> 4 -> music_final_output out s = out.
Proof. intros out s H1 H2 H4. unfold music_final_output.
  rewrite (proj2 (Z.eqb_neq s 1) H1). rewrite (proj2 (Z.eqb_neq s 2) H2).
  rewrite (proj2 (Z.eqb_neq s 4) H4). reflexivity. Qed.

Ltac nss_reduce :=
  unfold note_state_step;
  repeat match goal with
  | H : ?x <> ?y |- context[Z.eqb ?x ?y] => rewrite (proj2 (Z.eqb_neq x y) H)
  end; reflexivity.

(* Combined per-branch step results. *)
Lemma branch_space_1 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 32 -> music_prefix_state i l = 1 ->
  music_prefix_output (i+1) l = app (music_prefix_output i l) (cons 4 nil) /\ music_prefix_state (i+1) l = 0.
Proof. intros i l Hi HZ Hs. split.
  - rewrite (music_prefix_output_space i l Hi HZ). rewrite Hs. apply mfo_1.
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ. apply nss_space. Qed.
Lemma branch_space_2 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 32 -> music_prefix_state i l = 2 ->
  music_prefix_output (i+1) l = app (music_prefix_output i l) (cons 2 nil) /\ music_prefix_state (i+1) l = 0.
Proof. intros i l Hi HZ Hs. split.
  - rewrite (music_prefix_output_space i l Hi HZ). rewrite Hs. apply mfo_2.
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ. apply nss_space. Qed.
Lemma branch_space_4 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 32 -> music_prefix_state i l = 4 ->
  music_prefix_output (i+1) l = app (music_prefix_output i l) (cons 1 nil) /\ music_prefix_state (i+1) l = 0.
Proof. intros i l Hi HZ Hs. split.
  - rewrite (music_prefix_output_space i l Hi HZ). rewrite Hs. apply mfo_4.
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ. apply nss_space. Qed.
Lemma branch_space_other : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 32 ->
  music_prefix_state i l <> 1 -> music_prefix_state i l <> 2 -> music_prefix_state i l <> 4 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 0.
Proof. intros i l Hi HZ H1 H2 H4. split.
  - rewrite (music_prefix_output_space i l Hi HZ). apply mfo_other; assumption.
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ. apply nss_space. Qed.

Lemma branch_ns_0_111 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 111 -> music_prefix_state i l = 0 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 1.
Proof. intros i l Hi HZ Hs. split.
  - apply music_prefix_output_nonspace; [assumption | rewrite HZ; lia].
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ, Hs. reflexivity. Qed.
Lemma branch_ns_0_46 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 46 -> music_prefix_state i l = 0 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 3.
Proof. intros i l Hi HZ Hs. split.
  - apply music_prefix_output_nonspace; [assumption | rewrite HZ; lia].
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ, Hs. reflexivity. Qed.
Lemma branch_ns_1_124 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 124 -> music_prefix_state i l = 1 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 2.
Proof. intros i l Hi HZ Hs. split.
  - apply music_prefix_output_nonspace; [assumption | rewrite HZ; lia].
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ, Hs. reflexivity. Qed.
Lemma branch_ns_3_124 : forall i l, 0 <= i < Zlength l -> Znth i l 0 = 124 -> music_prefix_state i l = 3 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 4.
Proof. intros i l Hi HZ Hs. split.
  - apply music_prefix_output_nonspace; [assumption | rewrite HZ; lia].
  - rewrite (music_prefix_state_step i l Hi). rewrite HZ, Hs. reflexivity. Qed.
Lemma branch_ns_3_other : forall i l, 0 <= i < Zlength l -> Znth i l 0 <> 32 -> Znth i l 0 <> 124 -> music_prefix_state i l = 3 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 5.
Proof. intros i l Hi H32 H124 Hs. split.
  - apply music_prefix_output_nonspace; assumption.
  - rewrite (music_prefix_state_step i l Hi). rewrite Hs. nss_reduce. Qed.
Lemma branch_ns_1_other : forall i l, 0 <= i < Zlength l -> Znth i l 0 <> 32 -> Znth i l 0 <> 124 -> music_prefix_state i l = 1 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 5.
Proof. intros i l Hi H32 H124 Hs. split.
  - apply music_prefix_output_nonspace; assumption.
  - rewrite (music_prefix_state_step i l Hi). rewrite Hs. nss_reduce. Qed.
Lemma branch_ns_0_other : forall i l, 0 <= i < Zlength l -> Znth i l 0 <> 32 -> Znth i l 0 <> 111 -> Znth i l 0 <> 46 -> music_prefix_state i l = 0 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 5.
Proof. intros i l Hi H32 H111 H46 Hs. split.
  - apply music_prefix_output_nonspace; assumption.
  - rewrite (music_prefix_state_step i l Hi). rewrite Hs. nss_reduce. Qed.
Lemma branch_ns_else : forall i l, 0 <= i < Zlength l -> Znth i l 0 <> 32 -> music_prefix_state i l <> 0 -> music_prefix_state i l <> 1 -> music_prefix_state i l <> 3 ->
  music_prefix_output (i+1) l = music_prefix_output i l /\ music_prefix_state (i+1) l = 5.
Proof. intros i l Hi H32 H0 H1 H3. split.
  - apply music_prefix_output_nonspace; assumption.
  - rewrite (music_prefix_state_step i l Hi). nss_reduce. Qed.

Ltac bridge_znth := rewrite app_Znth1 in * by lia.

(* ================================================================= *)
(* Witness proofs.                                                    *)
(* ================================================================= *)

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process.
  subst retval_3 music_string_pre.
  Exists 0.
  rewrite music_prefix_output_0, music_prefix_state_0.
  sep_apply (IntArray.undef_full_to_undef_seg retval_2 (len + 1)).
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process.
  bridge_znth.
  assert (Hne1 : music_prefix_state i l <> 1) by congruence.
  assert (Hne2 : music_prefix_state i l <> 2) by congruence.
  assert (Hne4 : music_prefix_state i l <> 4) by congruence.
  destruct (branch_space_other i l ltac:(lia) ltac:(assumption) Hne1 Hne2 Hne4) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 4) by congruence.
  destruct (branch_space_4 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists (cur_size_2 + 1).
  rewrite Hout, Hst.
  entailer!.
  rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 2) by congruence.
  destruct (branch_space_2 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists (cur_size_2 + 1).
  rewrite Hout, Hst.
  entailer!.
  rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 1) by congruence.
  destruct (branch_space_1 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists (cur_size_2 + 1).
  rewrite Hout, Hst.
  entailer!.
  rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 0) by congruence.
  destruct (branch_ns_0_111 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 0) by congruence.
  destruct (branch_ns_0_46 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 1) by congruence.
  destruct (branch_ns_1_124 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 3) by congruence.
  destruct (branch_ns_3_124 i l ltac:(lia) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 3) by congruence.
  destruct (branch_ns_3_other i l ltac:(lia) ltac:(assumption) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 1) by congruence.
  destruct (branch_ns_1_other i l ltac:(lia) ltac:(assumption) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Proof.
  pre_process.
  bridge_znth.
  assert (Hmps : music_prefix_state i l = 0) by congruence.
  destruct (branch_ns_0_other i l ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) Hmps) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Proof.
  pre_process.
  bridge_znth.
  assert (Hne0 : music_prefix_state i l <> 0) by congruence.
  assert (Hne1 : music_prefix_state i l <> 1) by congruence.
  assert (Hne3 : music_prefix_state i l <> 3) by congruence.
  destruct (branch_ns_else i l ltac:(lia) ltac:(assumption) Hne0 Hne1 Hne3) as [Hout Hst].
  Exists cur_size_2.
  rewrite Hout, Hst.
  entailer!.
Qed.

Lemma proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = Zlength l) by lia.
  assert (Hspec : app (music_prefix_output i l) (cons 4 nil) = music_output l).
  { rewrite music_output_eq. rewrite <- Hi.
    assert (Hmps : music_prefix_state i l = 1) by congruence.
    rewrite Hmps. rewrite mfo_1. reflexivity. }
  Exists data_2 (app (music_prefix_output i l) (cons 4 nil)) (cur_size + 1).
  entailer!;
    first [ unfold problem_17_spec; symmetry; exact Hspec
          | rewrite Zlength_app_cons; lia
          | lia
          | assumption ].
Qed.

Lemma proof_of_p017_parse_music_return_wit_2 : p017_parse_music_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = Zlength l) by lia.
  assert (Hspec : app (music_prefix_output i l) (cons 2 nil) = music_output l).
  { rewrite music_output_eq. rewrite <- Hi.
    assert (Hmps : music_prefix_state i l = 2) by congruence.
    rewrite Hmps. rewrite mfo_2. reflexivity. }
  Exists data_2 (app (music_prefix_output i l) (cons 2 nil)) (cur_size + 1).
  entailer!;
    first [ unfold problem_17_spec; symmetry; exact Hspec
          | rewrite Zlength_app_cons; lia
          | lia
          | assumption ].
Qed.

Lemma proof_of_p017_parse_music_return_wit_3 : p017_parse_music_return_wit_3.
Proof.
  pre_process.
  assert (Hi : i = Zlength l) by lia.
  assert (Hspec : app (music_prefix_output i l) (cons 1 nil) = music_output l).
  { rewrite music_output_eq. rewrite <- Hi.
    assert (Hmps : music_prefix_state i l = 4) by congruence.
    rewrite Hmps. rewrite mfo_4. reflexivity. }
  Exists data_2 (app (music_prefix_output i l) (cons 1 nil)) (cur_size + 1).
  entailer!;
    first [ unfold problem_17_spec; symmetry; exact Hspec
          | rewrite Zlength_app_cons; lia
          | lia
          | assumption ].
Qed.

Lemma proof_of_p017_parse_music_return_wit_4 : p017_parse_music_return_wit_4.
Proof.
  pre_process.
  assert (Hi : i = Zlength l) by lia.
  assert (Hspec : music_prefix_output i l = music_output l).
  { rewrite music_output_eq. rewrite <- Hi.
    assert (Hne1 : music_prefix_state i l <> 1) by congruence.
    assert (Hne2 : music_prefix_state i l <> 2) by congruence.
    assert (Hne4 : music_prefix_state i l <> 4) by congruence.
    rewrite (mfo_other (music_prefix_output i l) (music_prefix_state i l) Hne1 Hne2 Hne4). reflexivity. }
  Exists data_2 (music_prefix_output i l) cur_size.
  entailer!;
    first [ unfold problem_17_spec; symmetry; exact Hspec
          | lia
          | assumption ].
Qed.
