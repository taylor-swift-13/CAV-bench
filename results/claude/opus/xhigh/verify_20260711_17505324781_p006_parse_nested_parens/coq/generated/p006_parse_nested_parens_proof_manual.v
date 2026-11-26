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
From SimpleC.EE.CAV.verify_20260711_17505324781_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p006_parse_nested_parens.
Local Open Scope sac.

(* ===================================================================== *)
(* Helper lemmas: one-character unfolding of the scanning fixpoint.       *)
(* These express the mathematical fact that scanning i+1 characters is    *)
(* the same as scanning i characters and taking one step; they are pure   *)
(* facts about the paren_scan_aux fixpoint, proved by induction.          *)
(* app / cons used explicitly to avoid string_scope's ++ notation.        *)
(* ===================================================================== *)

Lemma paren_scan_aux_snoc :
  forall (xs : list Z) (x : Z) (out : list Z) (ig lvl mx : Z),
    paren_scan_aux (app xs (cons x nil)) out ig lvl mx =
    (paren_step_output (paren_state_out (paren_scan_aux xs out ig lvl mx))
                       (paren_state_in_group (paren_scan_aux xs out ig lvl mx))
                       (paren_state_max (paren_scan_aux xs out ig lvl mx)) x,
     paren_step_in_group (paren_state_in_group (paren_scan_aux xs out ig lvl mx)) x,
     paren_step_level (paren_state_in_group (paren_scan_aux xs out ig lvl mx))
                      (paren_state_level (paren_scan_aux xs out ig lvl mx)) x,
     paren_step_max (paren_state_in_group (paren_scan_aux xs out ig lvl mx))
                    (paren_state_level (paren_scan_aux xs out ig lvl mx))
                    (paren_state_max (paren_scan_aux xs out ig lvl mx)) x).
Proof.
  induction xs as [| c xs' IH]; intros x out ig lvl mx.
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma paren_prefix_state_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l) (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l) (paren_prefix_max i l) (Znth i l 0)).
Proof.
  intros l i Hi.
  assert (Hsub : sublist 0 (i + 1) l = app (sublist 0 i l) (cons (Znth i l 0) nil)).
  { rewrite (@sublist_split Z 0 (i + 1) i l) by lia.
    rewrite (@sublist_single Z 0 i l) by lia. reflexivity. }
  unfold paren_prefix_state.
  rewrite Hsub.
  rewrite paren_scan_aux_snoc.
  unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_level, paren_prefix_max, paren_prefix_state.
  reflexivity.
Qed.

Lemma paren_prefix_output_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    paren_prefix_output (i + 1) l =
    paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l) (paren_prefix_max i l) (Znth i l 0).
Proof.
  intros l i Hi. unfold paren_prefix_output at 1.
  rewrite paren_prefix_state_step by lia. reflexivity.
Qed.

Lemma paren_prefix_in_group_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    paren_prefix_in_group (i + 1) l =
    paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0).
Proof.
  intros l i Hi. unfold paren_prefix_in_group at 1.
  rewrite paren_prefix_state_step by lia. reflexivity.
Qed.

Lemma paren_prefix_level_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    paren_prefix_level (i + 1) l =
    paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0).
Proof.
  intros l i Hi. unfold paren_prefix_level at 1.
  rewrite paren_prefix_state_step by lia. reflexivity.
Qed.

Lemma paren_prefix_max_step :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    paren_prefix_max (i + 1) l =
    paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l) (paren_prefix_max i l) (Znth i l 0).
Proof.
  intros l i Hi. unfold paren_prefix_max at 1.
  rewrite paren_prefix_state_step by lia. reflexivity.
Qed.

Lemma paren_prefix_0 :
  forall l,
    paren_prefix_output 0 l = nil /\
    paren_prefix_in_group 0 l = 0 /\
    paren_prefix_level 0 l = 0 /\
    paren_prefix_max 0 l = 0.
Proof.
  intros l.
  unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_level, paren_prefix_max, paren_prefix_state.
  rewrite (Zsublist_nil l 0 0) by lia.
  simpl. auto.
Qed.

Lemma paren_prefix_full :
  forall l,
    paren_prefix_state (Zlength l) l = paren_scan_aux l nil 0 0 0.
Proof.
  intros l. unfold paren_prefix_state.
  rewrite (sublist_self l (Zlength l)) by reflexivity. reflexivity.
Qed.

(* Znth read of an interior element ignores the appended terminating 0. *)
Lemma Znth_l0 :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros l i Hi. apply (@app_Znth1 Z 0 l (cons 0 nil) i). lia.
Qed.

(* ===================================================================== *)
(* Witness proofs                                                         *)
(* ===================================================================== *)

Lemma proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Proof.
  pre_process.
  subst retval_3. subst paren_string_pre.
  pose proof (paren_prefix_0 l) as [Ho [Hig [Hlv Hmx]]].
  Exists 0.
  rewrite Ho, Hig, Hlv, Hmx.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 len).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  { cancel. }
  split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hii : 0 <= i < Zlength l) by lia.
  assert (Hc : Znth i l 0 = 32) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hg1 : paren_prefix_in_group i l = 1) by lia.
  assert (Hmax : paren_prefix_max i l = max_level) by lia.
  assert (Hlev : paren_prefix_level i l = level) by lia.
  assert (HOo : paren_prefix_output (i + 1) l = app (paren_prefix_output i l) (cons max_level nil)).
  { rewrite (paren_prefix_output_step l i Hii), Hc, Hg1, Hmax.
    unfold paren_step_output, paren_final_output. reflexivity. }
  assert (HOig : paren_prefix_in_group (i + 1) l = 0).
  { rewrite (paren_prefix_in_group_step l i Hii), Hc.
    unfold paren_step_in_group. reflexivity. }
  assert (HOlv : paren_prefix_level (i + 1) l = 0).
  { rewrite (paren_prefix_level_step l i Hii), Hc, Hg1.
    unfold paren_step_level. reflexivity. }
  assert (HOmx : paren_prefix_max (i + 1) l = 0).
  { rewrite (paren_prefix_max_step l i Hii), Hc, Hg1.
    unfold paren_step_max. reflexivity. }
  Exists (out_size_2 + 1).
  rewrite HOo, HOig, HOlv, HOmx.
  split_pure_spatial.
  { cancel (IntArray.seg data 0 (out_size_2 + 1) (app (paren_prefix_output i l) (cons max_level nil))).
    cancel. }
  split_pures; dump_pre_spatial; (assumption || lia || (rewrite Zlength_app_cons; lia)).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_2 : p006_parse_nested_parens_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hii : 0 <= i < Zlength l) by lia.
  assert (Hc : Znth i l 0 = 32) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hg0 : paren_prefix_in_group i l = 0) by lia.
  assert (Hmax : paren_prefix_max i l = max_level) by lia.
  assert (Hlev : paren_prefix_level i l = level) by lia.
  assert (HOo : paren_prefix_output (i + 1) l = paren_prefix_output i l).
  { rewrite (paren_prefix_output_step l i Hii), Hc, Hg0.
    unfold paren_step_output, paren_final_output. reflexivity. }
  assert (HOig : paren_prefix_in_group (i + 1) l = 0).
  { rewrite (paren_prefix_in_group_step l i Hii), Hc.
    unfold paren_step_in_group. reflexivity. }
  assert (HOlv : paren_prefix_level (i + 1) l = level).
  { rewrite (paren_prefix_level_step l i Hii), Hc, Hg0, Hlev.
    unfold paren_step_level. reflexivity. }
  assert (HOmx : paren_prefix_max (i + 1) l = max_level).
  { rewrite (paren_prefix_max_step l i Hii), Hc, Hg0, Hmax.
    unfold paren_step_max. reflexivity. }
  Exists out_size_2.
  rewrite HOo, HOig, HOlv, HOmx.
  split_pure_spatial.
  { cancel (IntArray.seg data 0 out_size_2 (paren_prefix_output i l)).
    cancel. }
  split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_3 : p006_parse_nested_parens_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hii : 0 <= i < Zlength l) by lia.
  assert (Hc : Znth i l 0 = 40) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hmax : paren_prefix_max i l = max_level) by lia.
  assert (Hlev : paren_prefix_level i l = level) by lia.
  assert (HOo : paren_prefix_output (i + 1) l = paren_prefix_output i l).
  { rewrite (paren_prefix_output_step l i Hii), Hc.
    unfold paren_step_output. reflexivity. }
  assert (HOig : paren_prefix_in_group (i + 1) l = 1).
  { rewrite (paren_prefix_in_group_step l i Hii), Hc.
    unfold paren_step_in_group. reflexivity. }
  assert (HOlv : paren_prefix_level (i + 1) l = level + 1).
  { rewrite (paren_prefix_level_step l i Hii), Hc, Hlev.
    unfold paren_step_level. reflexivity. }
  assert (HOmx : paren_prefix_max (i + 1) l = level + 1).
  { rewrite (paren_prefix_max_step l i Hii), Hc, Hlev, Hmax.
    unfold paren_step_max, paren_zmax.
    rewrite (proj2 (Z.leb_le max_level (level + 1)) ltac:(lia)).
    reflexivity. }
  Exists out_size_2.
  rewrite HOo, HOig, HOlv, HOmx.
  split_pure_spatial.
  { cancel (IntArray.seg data 0 out_size_2 (paren_prefix_output i l)).
    cancel. }
  split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_4 : p006_parse_nested_parens_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hii : 0 <= i < Zlength l) by lia.
  assert (Hc : Znth i l 0 = 40) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hmax : paren_prefix_max i l = max_level) by lia.
  assert (Hlev : paren_prefix_level i l = level) by lia.
  assert (HOo : paren_prefix_output (i + 1) l = paren_prefix_output i l).
  { rewrite (paren_prefix_output_step l i Hii), Hc.
    unfold paren_step_output. reflexivity. }
  assert (HOig : paren_prefix_in_group (i + 1) l = 1).
  { rewrite (paren_prefix_in_group_step l i Hii), Hc.
    unfold paren_step_in_group. reflexivity. }
  assert (HOlv : paren_prefix_level (i + 1) l = level + 1).
  { rewrite (paren_prefix_level_step l i Hii), Hc, Hlev.
    unfold paren_step_level. reflexivity. }
  assert (HOmx : paren_prefix_max (i + 1) l = max_level).
  { rewrite (paren_prefix_max_step l i Hii), Hc, Hlev, Hmax.
    unfold paren_step_max, paren_zmax.
    destruct (Z.leb max_level (level + 1)) eqn:E.
    - apply Z.leb_le in E. change (level + 1 = max_level). lia.
    - reflexivity. }
  Exists out_size_2.
  rewrite HOo, HOig, HOlv, HOmx.
  split_pure_spatial.
  { cancel (IntArray.seg data 0 out_size_2 (paren_prefix_output i l)).
    cancel. }
  split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_5 : p006_parse_nested_parens_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hii : 0 <= i < Zlength l) by lia.
  assert (Hc32 : Znth i l 0 <> 32) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hc40 : Znth i l 0 <> 40) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hmax : paren_prefix_max i l = max_level) by lia.
  assert (Hlev : paren_prefix_level i l = level) by lia.
  assert (HOo : paren_prefix_output (i + 1) l = paren_prefix_output i l).
  { rewrite (paren_prefix_output_step l i Hii).
    unfold paren_step_output.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - apply Z.eqb_eq in E. congruence.
    - reflexivity. }
  assert (HOig : paren_prefix_in_group (i + 1) l = 1).
  { rewrite (paren_prefix_in_group_step l i Hii).
    unfold paren_step_in_group.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - apply Z.eqb_eq in E. congruence.
    - reflexivity. }
  assert (HOlv : paren_prefix_level (i + 1) l = level - 1).
  { rewrite (paren_prefix_level_step l i Hii), Hlev.
    unfold paren_step_level.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E32.
    - apply Z.eqb_eq in E32. congruence.
    - destruct (Z.eqb (Znth i l 0) 40) eqn:E40.
      + apply Z.eqb_eq in E40. congruence.
      + rewrite (proj2 (Z.ltb_lt 0 level) ltac:(lia)). reflexivity. }
  assert (HOmx : paren_prefix_max (i + 1) l = max_level).
  { rewrite (paren_prefix_max_step l i Hii), Hmax.
    unfold paren_step_max.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E32.
    - apply Z.eqb_eq in E32. congruence.
    - destruct (Z.eqb (Znth i l 0) 40) eqn:E40.
      + apply Z.eqb_eq in E40. congruence.
      + reflexivity. }
  Exists out_size_2.
  rewrite HOo, HOig, HOlv, HOmx.
  split_pure_spatial.
  { cancel (IntArray.seg data 0 out_size_2 (paren_prefix_output i l)).
    cancel. }
  split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_6 : p006_parse_nested_parens_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hii : 0 <= i < Zlength l) by lia.
  assert (Hc32 : Znth i l 0 <> 32) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hc40 : Znth i l 0 <> 40) by (rewrite <- (Znth_l0 l i Hii); assumption).
  assert (Hmax : paren_prefix_max i l = max_level) by lia.
  assert (Hlev : paren_prefix_level i l = level) by lia.
  assert (HOo : paren_prefix_output (i + 1) l = paren_prefix_output i l).
  { rewrite (paren_prefix_output_step l i Hii).
    unfold paren_step_output.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - apply Z.eqb_eq in E. congruence.
    - reflexivity. }
  assert (HOig : paren_prefix_in_group (i + 1) l = 1).
  { rewrite (paren_prefix_in_group_step l i Hii).
    unfold paren_step_in_group.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - apply Z.eqb_eq in E. congruence.
    - reflexivity. }
  assert (HOlv : paren_prefix_level (i + 1) l = 0).
  { rewrite (paren_prefix_level_step l i Hii), Hlev.
    unfold paren_step_level.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E32.
    - apply Z.eqb_eq in E32. congruence.
    - destruct (Z.eqb (Znth i l 0) 40) eqn:E40.
      + apply Z.eqb_eq in E40. congruence.
      + rewrite (proj2 (Z.ltb_ge 0 level) ltac:(lia)). reflexivity. }
  assert (HOmx : paren_prefix_max (i + 1) l = max_level).
  { rewrite (paren_prefix_max_step l i Hii), Hmax.
    unfold paren_step_max.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E32.
    - apply Z.eqb_eq in E32. congruence.
    - destruct (Z.eqb (Znth i l 0) 40) eqn:E40.
      + apply Z.eqb_eq in E40. congruence.
      + reflexivity. }
  Exists out_size_2.
  rewrite HOo, HOig, HOlv, HOmx.
  split_pure_spatial.
  { cancel (IntArray.seg data 0 out_size_2 (paren_prefix_output i l)).
    cancel. }
  split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Proof.
  pre_process.
  assert (HZ : Zlength l = len) by assumption.
  assert (Hi : i = len) by lia. subst i.
  assert (Hst : paren_prefix_state len l = paren_scan_aux l nil 0 0 0).
  { rewrite <- HZ. apply paren_prefix_full. }
  assert (Hig' : paren_prefix_in_group len l = 1) by lia.
  assert (Hmx' : paren_prefix_max len l = max_level) by lia.
  assert (Hout_S : paren_state_out (paren_scan_aux l nil 0 0 0) = paren_prefix_output len l).
  { unfold paren_prefix_output. rewrite Hst. reflexivity. }
  assert (Hig_S : paren_state_in_group (paren_scan_aux l nil 0 0 0) = 1).
  { unfold paren_prefix_in_group in Hig'. rewrite Hst in Hig'. exact Hig'. }
  assert (Hmx_S : paren_state_max (paren_scan_aux l nil 0 0 0) = max_level).
  { unfold paren_prefix_max in Hmx'. rewrite Hst in Hmx'. exact Hmx'. }
  assert (Hspec : paren_output l = app (paren_prefix_output len l) (cons max_level nil)).
  { unfold paren_output. cbv zeta.
    rewrite Hout_S, Hig_S, Hmx_S.
    unfold paren_final_output. reflexivity. }
  Exists data_2 (app (paren_prefix_output len l) (cons max_level nil)) (out_size + 1).
  split_pure_spatial.
  { cancel (IntArray.seg data_2 0 (out_size + 1) (app (paren_prefix_output len l) (cons max_level nil))).
    cancel. }
  split_pures; dump_pre_spatial;
    (assumption || lia || (rewrite Zlength_app_cons; lia) ||
     (unfold problem_6_spec; rewrite Hspec; reflexivity)).
Qed.

Lemma proof_of_p006_parse_nested_parens_return_wit_2 : p006_parse_nested_parens_return_wit_2.
Proof.
  pre_process.
  assert (HZ : Zlength l = len) by assumption.
  assert (Hi : i = len) by lia. subst i.
  assert (Hst : paren_prefix_state len l = paren_scan_aux l nil 0 0 0).
  { rewrite <- HZ. apply paren_prefix_full. }
  assert (Hig' : paren_prefix_in_group len l = 0) by lia.
  assert (Hout_S : paren_state_out (paren_scan_aux l nil 0 0 0) = paren_prefix_output len l).
  { unfold paren_prefix_output. rewrite Hst. reflexivity. }
  assert (Hig_S : paren_state_in_group (paren_scan_aux l nil 0 0 0) = 0).
  { unfold paren_prefix_in_group in Hig'. rewrite Hst in Hig'. exact Hig'. }
  assert (Hspec : paren_output l = paren_prefix_output len l).
  { unfold paren_output. cbv zeta.
    rewrite Hout_S, Hig_S.
    unfold paren_final_output. reflexivity. }
  Exists data_2 (paren_prefix_output len l) out_size.
  split_pure_spatial.
  { cancel (IntArray.seg data_2 0 out_size (paren_prefix_output len l)).
    cancel. }
  split_pures; dump_pre_spatial;
    (assumption || lia || (unfold problem_6_spec; rewrite Hspec; reflexivity)).
Qed.
