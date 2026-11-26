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
From SimpleC.EE.CAV.proof_20260626_00263614153_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p154_cycpattern_check.
Local Open Scope sac.

Lemma proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  change (m_pre < 1073741823) in H3.
  lia.
Qed.

Lemma proof_of_rotation_match_at_safety_wit_4 : rotation_match_at_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  change (m_pre < 1073741823) in H3.
  lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_match_progress, rotation_prefix.
  split.
  - intros _. intros k Hk. lia.
  - intros Hbad. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_1 : rotation_match_at_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rot_index.
  destruct ((shift_pre + j <? m_pre)%Z) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_2 : rotation_match_at_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rot_index.
  destruct ((shift_pre + j <? m_pre)%Z) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_3 : rotation_match_at_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rot_index.
  destruct ((shift_pre + j <? m_pre)%Z) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_2_4 : rotation_match_at_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rot_index.
  destruct ((shift_pre + j <? m_pre)%Z) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_3_1 : rotation_match_at_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_mismatch, rotation_prefix in *.
  assert (Znth (pos_pre + j) a_l 0 <> Znth idx b_l 0) as Hneq.
  {
    intro Heq. apply H.
    rewrite app_Znth1 by (rewrite H6; lia).
    rewrite app_Znth1 by (rewrite H7; lia).
    exact Heq.
  }
  split.
  - lia.
  - intros _. exists j. split; [lia|].
    rewrite H7. rewrite <- H20. exact Hneq.
Qed.

Lemma proof_of_rotation_match_at_entail_wit_3_2 : rotation_match_at_entail_wit_3_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_mismatch in *.
  split.
  - lia.
  - intros _.
    destruct (proj2 H22 H21) as [k [Hk1 Hk2]].
    exists k. split; [lia|exact Hk2].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_3_3 : rotation_match_at_entail_wit_3_3.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_mismatch in *.
  split.
  - lia.
  - intros _.
    destruct (proj2 H22 H21) as [k [Hk1 Hk2]].
    exists k. split; [lia|exact Hk2].
Qed.

Lemma proof_of_rotation_match_at_entail_wit_3_4 : rotation_match_at_entail_wit_3_4.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_match_progress, rotation_prefix in *.
  assert (Znth (pos_pre + j) a_l 0 = Znth idx b_l 0) as Heq.
  {
    rewrite app_Znth1 in H by (rewrite H6; lia).
    rewrite app_Znth1 in H by (rewrite H7; lia).
    exact H.
  }
  split.
  - intros _ k Hk.
    pose proof (proj1 H22 H21) as Hpref.
    destruct (Z_lt_ge_dec k j).
    + apply Hpref. lia.
    + assert (k = j) by lia. subst k.
      rewrite H7. rewrite <- H20. exact Heq.
  - lia.
Qed.

Lemma proof_of_rotation_match_at_return_wit_1 : rotation_match_at_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_match_progress, rotation_match_at_spec, rotation_prefix, rotation_mismatch in *.
  intros Hspec.
  destruct (proj2 H17 H16) as [k [Hk1 Hk2]].
  destruct Hspec as [_ [_ [_ Hprefix]]].
  assert (0 <= k < Zlength b_l) by (rewrite H5; lia).
  specialize (Hprefix k H18).
  contradiction.
Qed.

Lemma proof_of_rotation_match_at_return_wit_2 : rotation_match_at_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_match_progress, rotation_match_at_spec, rotation_prefix in *.
  repeat split; try lia.
  intros k Hk.
  assert (0 <= k < j) by lia.
  apply (proj1 H17 H16).
  exact H18.
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_1 : rotation_occurs_at_shift_entail_wit_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_shift_search, rotation_match_at_spec.
  split.
  - lia.
  - intros p Hp. lia.
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_1 : rotation_occurs_at_shift_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_shift_search in *.
  split.
  - intros _. exists pos. split; [lia|exact H3].
  - lia.
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_2 : rotation_occurs_at_shift_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_shift_search in *.
  split.
  - intros _. exists pos. split; [lia|exact H3].
  - lia.
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_3 : rotation_occurs_at_shift_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_shift_search in *.
  split.
  - lia.
  - intros _ p Hp.
    destruct (Z_lt_ge_dec p pos).
    + apply (proj2 H21 H20). lia.
    + assert (p = pos) by lia. subst p. exact H3.
Qed.

Lemma proof_of_rotation_occurs_at_shift_entail_wit_2_4 : rotation_occurs_at_shift_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_shift_search in *.
  split.
  - intros _.
    destruct (proj1 H21 H20) as [p [Hp Hmatch]].
    exists p. split; [lia|exact Hmatch].
  - lia.
Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_1 : rotation_occurs_at_shift_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold rotation_shift_search, rotation_shift_has_match in *.
  intros [p [Hp1 [Hp2 Hmatch]]].
  apply (proj2 H16 H15 p).
  - lia.
  - exact Hmatch.
Qed.

Lemma proof_of_rotation_occurs_at_shift_return_wit_2 : rotation_occurs_at_shift_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold rotation_shift_search, rotation_shift_has_match in *.
  destruct (proj1 H16 H15) as [p [Hp Hmatch]].
  exists p. split; [lia|].
  destruct Hmatch as [Hp0 [Hshift [Hp2 Hpref]]].
  repeat split; try assumption.
Qed.

Lemma proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_3 : p154_cycpattern_check_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_entail_wit_2_4 : p154_cycpattern_check_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_return_wit_4 : p154_cycpattern_check_return_wit_4.
Proof. Admitted. 

Lemma proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Proof.
  pre_process.
  entailer!.
  change (m < 2147483647) .
  match goal with
  | H : m < _ |- _ => change (m < 1073741823) in H
  end.
  lia.
Qed.
