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
From SimpleC.EE.CAV.verify_20260701_04290013867_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p154_cycpattern_check.
From SimpleC.EE.CAV.verify_20260701_04290013867_p154_cycpattern_check Require Import p154_cycpattern_check_lib.
Local Open Scope sac.

Lemma proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  Unshelve.
  all: change (2147483647 ÷ 2) with 1073741823 in *; lia.
Qed. 

Lemma proof_of_rotation_match_at_safety_wit_4 : rotation_match_at_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  Unshelve.
  all: change (2147483647 ÷ 2) with 1073741823 in *; lia.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_match_progress, rotation_prefix, rotation_mismatch.
  split.
  - intros _ kk Hk; lia.
  - intros Hbad; lia.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_2_1 : rotation_match_at_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  entailer!.
  Unshelve.
  unfold rot_index.
  destruct (Z.ltb_spec (shift_pre + j) m_pre).
  - lia.
  - reflexivity.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_2_2 : rotation_match_at_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  entailer!.
  Unshelve.
  unfold rot_index.
  destruct (Z.ltb_spec (shift_pre + j) m_pre).
  - lia.
  - reflexivity.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_2_3 : rotation_match_at_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  entailer!.
  Unshelve.
  unfold rot_index.
  destruct (Z.ltb_spec (shift_pre + j) m_pre).
  - reflexivity.
  - lia.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_2_4 : rotation_match_at_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  entailer!.
  Unshelve.
  unfold rot_index.
  destruct (Z.ltb_spec (shift_pre + j) m_pre).
  - reflexivity.
  - lia.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_3_1 : rotation_match_at_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_prefix, rotation_mismatch in *.
  split.
  - intros Hbad; lia.
  - intros _.
    exists j.
    split; [lia |].
    subst ok idx.
    rewrite app_Znth1 in H by (rewrite H6; lia).
    rewrite app_Znth1 in H by (rewrite H7; lia).
    rewrite H7.
    exact H.
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_3_2 : rotation_match_at_entail_wit_3_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_prefix, rotation_mismatch in *.
  match goal with
  | Hprog : (_ -> _) /\ (_ -> _) |- _ => destruct Hprog as [_ Hmis]
  end.
  split.
  - intros Hbad; lia.
  - intros _.
    subst ok.
    specialize (Hmis eq_refl).
    destruct Hmis as [kk [Hkk Hneq]].
    exists kk.
    split; [lia | exact Hneq].
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_3_3 : rotation_match_at_entail_wit_3_3.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_prefix, rotation_mismatch in *.
  match goal with
  | Hprog : (_ -> _) /\ (_ -> _) |- _ => destruct Hprog as [_ Hmis]
  end.
  split.
  - intros Hbad; lia.
  - intros _.
    subst ok.
    specialize (Hmis eq_refl).
    destruct Hmis as [kk [Hkk Hneq]].
    exists kk.
    split; [lia | exact Hneq].
Qed. 

Lemma proof_of_rotation_match_at_entail_wit_3_4 : rotation_match_at_entail_wit_3_4.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_match_progress, rotation_prefix, rotation_mismatch in *.
  match goal with
  | Hprog : (_ -> _) /\ (_ -> _) |- _ => destruct Hprog as [Hpref _]
  end.
  split.
  - intros _ kk Hkk.
    destruct (Z.eq_dec kk j) as [Heq | Hneq].
    + subst kk.
      subst ok idx.
      rewrite app_Znth1 in H by (rewrite H6; lia).
      rewrite app_Znth1 in H by (rewrite H7; lia).
      rewrite H7.
      exact H.
    + apply Hpref; lia.
  - intros Hbad; lia.
Qed. 

Lemma proof_of_rotation_match_at_return_wit_1 : rotation_match_at_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_match_at_spec, rotation_match_progress,
    rotation_prefix, rotation_mismatch in *.
  match goal with
  | Hprog : (_ -> _) /\ (_ -> _) |- _ => destruct Hprog as [_ Hmis]
  end.
  subst ok.
  intros Hspec.
  destruct Hspec as [_ [_ [_ Hpref]]].
  specialize (Hmis eq_refl).
  destruct Hmis as [kk [Hkk Hneq]].
  apply Hneq.
  apply Hpref.
  lia.
Qed. 

Lemma proof_of_rotation_match_at_return_wit_2 : rotation_match_at_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_at_spec, rotation_match_progress,
    rotation_prefix, rotation_mismatch in *.
  match goal with
  | Hprog : (_ -> _) /\ (_ -> _) |- _ => destruct Hprog as [Hpref _]
  end.
  subst ok.
  repeat split; try lia.
  intros kk Hkk.
  apply (Hpref eq_refl).
  rewrite H5 in Hkk.
  lia.
Qed. 

Lemma proof_of_rotation_occurs_at_shift_entail_wit_1 : rotation_occurs_at_shift_entail_wit_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_shift_search.
  split.
  - intros Hbad; discriminate.
  - intros _ p Hp; lia.
Qed. 

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_1 : rotation_occurs_at_shift_entail_wit_2_1.
Proof.
  pre_process.
  Left. Left. Right.
  entailer!.
  unfold rotation_shift_search.
  split.
  - intros _.
    exists pos.
    split; [lia |].
    match goal with
    | Hspec : rotation_match_at_spec _ _ _ _ |- _ => exact Hspec
    end.
  - intros Hbad; discriminate.
Qed. 

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_2 : rotation_occurs_at_shift_entail_wit_2_2.
Proof.
  pre_process.
  Left. Left. Right.
  entailer!.
  unfold rotation_shift_search.
  split.
  - intros _.
    exists pos.
    split; [lia |].
    match goal with
    | Hspec : rotation_match_at_spec _ _ _ _ |- _ => exact Hspec
    end.
  - intros Hbad; discriminate.
Qed. 

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_3 : rotation_occurs_at_shift_entail_wit_2_3.
Proof.
  pre_process.
  Left. Right.
  entailer!.
  unfold rotation_shift_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ => destruct Hsearch as [_ Hnone]
  end.
  split.
  - intros Hbad; lia.
  - intros _ p Hp Hspec.
    destruct (Z.eq_dec p pos) as [Heq | Hneq].
    + subst p.
      match goal with
      | Hnot : ~ rotation_match_at_spec _ _ _ _ |- _ => exact (Hnot Hspec)
      end.
    + subst found.
      apply (Hnone eq_refl p); [lia | exact Hspec].
Qed. 

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_4 : rotation_occurs_at_shift_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_shift_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ => destruct Hsearch as [Hex _]
  end.
  split.
  - intros _.
    subst found.
    destruct (Hex eq_refl) as [p [Hp Hspec]].
    exists p.
    split; [lia | exact Hspec].
  - intros Hbad; lia.
Qed. 

Lemma proof_of_rotation_occurs_at_shift_return_wit_1 : rotation_occurs_at_shift_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_shift_has_match, rotation_shift_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ => destruct Hsearch as [_ Hnone]
  end.
  subst found.
  intros [p [Hp [Hpm Hspec]]].
  apply (Hnone eq_refl p).
  - lia.
  - exact Hspec.
Qed. 

Lemma proof_of_rotation_occurs_at_shift_return_wit_2 : rotation_occurs_at_shift_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_shift_has_match, rotation_shift_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ => destruct Hsearch as [Hex _]
  end.
  subst found.
  destruct (Hex eq_refl) as [p [Hp Hspec]].
  exists p.
  destruct Hspec as [Hpos [Hshift [Hbound Hpref]]].
  repeat split; try lia.
  exact Hpref.
Qed. 

Lemma proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  Left.
  entailer!.
  unfold rotation_any_search.
  split.
  - intros Hbad; discriminate.
  - intros _ s Hs; lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Proof.
  pre_process.
  Left. Left. Right.
  entailer!.
  unfold rotation_any_search.
  split.
  - intros _.
    exists shift.
    split; [lia |].
    match goal with
    | Hmatch : rotation_shift_has_match _ _ _ |- _ => exact Hmatch
    end.
  - intros Hbad; lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Proof.
  pre_process.
  Left. Left. Right.
  entailer!.
  unfold rotation_any_search.
  split.
  - intros _.
    exists shift.
    split; [lia |].
    match goal with
    | Hmatch : rotation_shift_has_match _ _ _ |- _ => exact Hmatch
    end.
  - intros Hbad; lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_3 : p154_cycpattern_check_entail_wit_2_3.
Proof.
  pre_process.
  Left. Right.
  entailer!.
  unfold rotation_any_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ => destruct Hsearch as [_ Hnone]
  end.
  split.
  - intros Hbad; lia.
  - intros _ s Hs Hmatch.
    destruct (Z.eq_dec s shift) as [Heq | Hneq].
    + subst s.
      match goal with
      | Hnot : ~ rotation_shift_has_match _ _ _ |- _ => exact (Hnot Hmatch)
      end.
    + subst found.
      apply (Hnone eq_refl s); [lia | exact Hmatch].
Qed. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_4 : p154_cycpattern_check_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_any_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ => destruct Hsearch as [Hex _]
  end.
  split.
  - intros _.
    subst found.
    destruct (Hex eq_refl) as [s [Hs Hmatch]].
    exists s.
    split; [lia | exact Hmatch].
  - intros Hbad; lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Proof.
  pre_process.
  entailer!.
  subst found.
  unfold rotation_any_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ =>
      destruct Hsearch as [_ Hnone]
  end.
  eapply p154_problem_spec_no_match; eauto; try lia.
  intros s Hs Hhas.
  eapply Hnone; eauto; lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Proof.
  pre_process.
  entailer!.
  subst found.
  unfold rotation_any_search in *.
  match goal with
  | Hsearch : (_ -> _) /\ (_ -> _) |- _ =>
      destruct Hsearch as [Hex _]
  end.
  eapply p154_problem_spec_from_match; [reflexivity |].
  destruct (Hex eq_refl) as [s [Hs Hhas]].
  exists s; split; [lia | exact Hhas].
Qed. 

Lemma proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Proof.
  pre_process.
  entailer!.
  eapply p154_problem_spec_no_match; eauto; try lia.
  intros s Hs Hhas.
  unfold rotation_shift_has_match in Hhas.
  destruct Hhas as [p [Hp0 [Hpbound _]]].
  match goal with
  | Hla : Zlength a_l = n, Hlb : Zlength b_l = m |- _ =>
      rewrite Hla in Hpbound; rewrite Hlb in Hpbound
  end.
  lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_return_wit_4 : p154_cycpattern_check_return_wit_4.
Proof.
  pre_process.
  entailer!.
  eapply p154_problem_spec_empty_pattern; eauto; lia.
Qed. 

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Proof.
  pre_process.
  entailer!.
  Unshelve.
  all: change (2147483647 ÷ 2) with 1073741823 in *; lia.
Qed. 
