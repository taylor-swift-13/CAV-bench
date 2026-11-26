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
From SimpleC.EE.CAV.verify_20260708_14121919388_p129_minPath Require Import p129_minPath_goal.
From SimpleC.EE.CAV.verify_20260708_14121919388_p129_minPath Require Import p129_minPath_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.

Lemma proof_of_minPath_safety_wit_9_split_goal_1 : minPath_safety_wit_9_split_goal_1.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_minPath_safety_wit_9_split_goal_2 : minPath_safety_wit_9_split_goal_2.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof. aggressive_pre_process. Qed.

Lemma proof_of_minPath_entail_wit_1_split_goal_1 : minPath_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold find_one_scan_state_129, no_one_before_129, scanned_before_129.
  entailer!.
  right.
  intros r c Hscan.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_1_split_goal_2 : minPath_entail_wit_1_split_goal_2.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_minPath_entail_wit_1_split_goal_spatial : minPath_entail_wit_1_split_goal_spatial.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold find_one_scan_state_129, no_one_before_129, scanned_before_129.
  repeat split; try lia.
  right.
  intros r c Hscan.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_2_split_goal_1 : minPath_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite <- (Znth_indep rows i __default__List_Z nil) by lia.
  apply PreH13; lia.
Qed.

Lemma proof_of_minPath_entail_wit_2_split_goal_2 : minPath_entail_wit_2_split_goal_2.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_minPath_entail_wit_2_split_goal_spatial : minPath_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  rewrite <- (Znth_indep rows i __default__List_Z nil) by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite <- (Znth_indep rows i __default__List_Z nil) by lia.
    entailer!.
  - rewrite <- (Znth_indep rows i __default__List_Z nil) by lia.
    apply PreH13; lia.
Qed.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_1 : minPath_entail_wit_4_1_split_goal_1.
Proof.
  pre_process.
  unfold find_one_scan_state_129, one_pos_z_129.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_spatial : minPath_entail_wit_4_1_split_goal_spatial.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold find_one_scan_state_129, one_pos_z_129.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_4_2_split_goal_1 : minPath_entail_wit_4_2_split_goal_1.
Proof.
  pre_process.
  unfold find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129 in *.
  entailer!.
  destruct PreH23 as (_ & _ & _ & _ & Hor).
  destruct Hor as [Hone | Hnone].
  - left; exact Hone.
  - right.
    intros r c Hscan.
    destruct Hscan as ((Hr0 & Hrn) & ((Hc0 & Hcn) & Hlex)).
    destruct Hlex as [Hlt | [Heq Hltc]].
    + apply Hnone; lia.
    + destruct (Z.eq_dec r i).
      * subst r.
        assert (c < j \/ c = j) by lia.
        destruct H as [Hc | ->].
        -- apply Hnone; lia.
        -- exact PreH1.
      * apply Hnone; lia.
Qed.

Lemma proof_of_minPath_entail_wit_4_2_split_goal_spatial : minPath_entail_wit_4_2_split_goal_spatial.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129 in *.
  repeat split; try lia.
  destruct PreH23 as (_ & _ & _ & _ & Hor).
  destruct Hor as [Hone | Hnone].
  - left; exact Hone.
  - right.
    intros r c Hscan.
    destruct Hscan as ((Hr0 & Hrn) & ((Hc0 & Hcn) & Hlex)).
    destruct Hlex as [Hlt | [Heq Hltc]].
    + apply Hnone; lia.
    + destruct (Z.eq_dec r i).
      * subst r.
        assert (c < j \/ c = j) by lia.
        destruct H as [Hc | ->].
        -- apply Hnone; lia.
        -- exact PreH1.
      * apply Hnone; lia.
Qed.

Lemma proof_of_minPath_entail_wit_5_split_goal_1 : minPath_entail_wit_5_split_goal_1.
Proof.
  pre_process.
  unfold find_one_scan_state_129, no_one_before_129, scanned_before_129 in *.
  entailer!.
  destruct PreH22 as (_ & _ & _ & _ & Hor).
  destruct Hor as [Hone | Hnone].
  - left; exact Hone.
  - right.
    intros r c Hscan.
    destruct Hscan as ((Hr0 & Hrn) & ((Hc0 & Hcn) & Hlex)).
    assert (j = n_pre) by lia.
    subst j.
    apply Hnone; lia.
Qed.

Lemma proof_of_minPath_entail_wit_5_split_goal_2 : minPath_entail_wit_5_split_goal_2.
Proof. pre_process; entailer!. Qed.

Lemma proof_of_minPath_entail_wit_5_split_goal_spatial : minPath_entail_wit_5_split_goal_spatial.
Proof.
  pre_process.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i n_pre row_ptr rows (Znth i rows nil)) as H.
  unfold StorePtrAsElement.storeA in H.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (IntArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in H.
  assert (0 <= i < n_pre) as Hi by lia.
  pose proof (H Hi) as Hm.
  rewrite sizeof_ptr.
  cancel (IntArray.undef_full data k_pre).
  sep_apply Hm.
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Proof.
  aggressive_pre_process.
  entailer!.
  - pose proof (IntPtrArray2.missing_i_merge_to_full
      grid_pre i n_pre row_ptr rows (Znth i rows nil)) as H.
    unfold StorePtrAsElement.storeA in H.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (IntArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in H.
    assert (0 <= i < n_pre) as Hi by lia.
    pose proof (H Hi) as Hm.
    rewrite sizeof_ptr.
    sep_apply Hm.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - unfold find_one_scan_state_129, no_one_before_129, scanned_before_129 in *.
    repeat split; try lia.
    destruct PreH22 as (_ & _ & _ & _ & Hor).
    destruct Hor as [Hone | Hnone].
    + left; exact Hone.
    + right.
      intros r c Hscan.
      destruct Hscan as ((Hr0 & Hrn) & ((Hc0 & Hcn) & Hlex)).
      assert (j = n_pre) by lia.
      subst j.
      apply Hnone; lia.
Qed.

Lemma proof_of_minPath_entail_wit_7_split_goal_1 : minPath_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_2 : minPath_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_3 : minPath_entail_wit_7_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_4 : minPath_entail_wit_7_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_5 : minPath_entail_wit_7_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_6 : minPath_entail_wit_7_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_spatial : minPath_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof.
  aggressive_pre_process.
  entailer!.
  - destruct PreH20 as (_ & _ & Hx & _ & _). lia.
  - destruct PreH20 as (_ & _ & Hx & _ & _). lia.
  - destruct PreH20 as (_ & _ & _ & Hy & _). lia.
  - destruct PreH20 as (_ & _ & _ & Hy & _). lia.
  - unfold find_one_state_129, find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129 in *.
    destruct PreH20 as (_ & _ & Hx & Hy & Hor).
    destruct Hor as [Hone | Hnone].
    + destruct Hone as (Hx0 & Hy0 & Hone1).
      destruct Hx as (_ & HxN).
      destruct Hy as (_ & HyN).
      repeat split; try lia; exact Hone1.
    + exfalso.
      rewrite (Znth_indep rows one_x __default__List_Z nil) in PreH19 by lia.
      apply (Hnone one_x one_y).
      repeat split; try lia.
      exact PreH19.
Qed.

Lemma proof_of_minPath_entail_wit_8_split_goal_1 : minPath_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8_split_goal_2 : minPath_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8_split_goal_spatial : minPath_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold checked_neighbor_min_129.
  repeat split; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_9_split_goal_1 : minPath_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_split_goal_spatial : minPath_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite <- (Znth_indep rows (x - 1) __default__List_Z nil) by lia.
    entailer!.
  - rewrite <- (Znth_indep rows (x - 1) __default__List_Z nil) by lia.
    apply PreH14; lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_1_split_goal_1 : minPath_entail_wit_10_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_1_split_goal_2 : minPath_entail_wit_10_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_1_split_goal_spatial : minPath_entail_wit_10_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
  destruct PreH17 as (Hstage & Hx & Hy & Hmin & Hforall & Hcase).
  repeat split; try lia.
  destruct Hcase as [Heq | [d [v [Hd _]]]].
  - left; exact Heq.
  - exfalso; lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_1 : minPath_entail_wit_10_2_split_goal_1.
Proof.
  unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
  destruct PreH12 as (_ & _ & _ & _ & Hforall & Hcase).
  repeat split; try lia.
  - intros d v Hd Hdir.
    assert (d = 0) by lia.
    subst d.
    destruct Hdir as [H0 | [H1 | [H2 | H3]]].
    + exact PreH1.
    + lia.
    + lia.
    + lia.
  - destruct Hcase as [Heq | Hbad].
    + left; exact Heq.
    + exfalso.
      destruct Hbad as [d [v [Hd _]]].
      lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_2 : minPath_entail_wit_10_2_split_goal_2.
Proof.
  pre_process.
  unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
  entailer!.
  intros r c Hrc.
  apply PreH11.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_3 : minPath_entail_wit_10_2_split_goal_3.
Proof.
  pre_process.
  entailer!.
  split; apply PreH10; lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_4 : minPath_entail_wit_10_2_split_goal_4.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_5 : minPath_entail_wit_10_2_split_goal_5.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_6 : minPath_entail_wit_10_2_split_goal_6.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_7 : minPath_entail_wit_10_2_split_goal_7.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_8 : minPath_entail_wit_10_2_split_goal_8.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_2_split_goal_spatial : minPath_entail_wit_10_2_split_goal_spatial.
Proof.
  eapply IntPtrArray2.missing_i_merge_to_full.
  + lia.
  + cancel.
  + cancel.
Qed.

Lemma proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  entailer!.
  - unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
    destruct PreH12 as (Hstage & Hx & Hy & Hmin & Hforall & Hcase).
    repeat split; try lia.
    + intros d v Hd Hdir.
      assert (d = 0) by lia.
      subst d.
      destruct Hdir as [H0 | [H1 | [H2 | H3]]]; try lia.
      exact PreH1.
    + destruct Hcase as [Heq | [d [v [Hd [Hdir Heq]]]]].
      * left; exact Heq.
      * exfalso; lia.
  - unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
    destruct PreH12 as (Hstage & Hx & Hy & Hmin & Hforall & Hcase).
    repeat split; try lia.
    + intros d v Hd Hdir.
      assert (d = 0) by lia.
      subst d.
      destruct Hdir as [H0 | [H1 | [H2 | H3]]]; try lia.
      exact PreH1.
    + destruct Hcase as [Heq | [d [v [Hd [Hdir Heq]]]]].
      * left; exact Heq.
      * exfalso; lia.
Qed.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_1 : minPath_entail_wit_10_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_2 : minPath_entail_wit_10_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_3 : minPath_entail_wit_10_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_4 : minPath_entail_wit_10_3_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_5 : minPath_entail_wit_10_3_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_6 : minPath_entail_wit_10_3_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_7 : minPath_entail_wit_10_3_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_8 : minPath_entail_wit_10_3_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3_split_goal_spatial : minPath_entail_wit_10_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_3 : minPath_entail_wit_10_3.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_11_split_goal_1 : minPath_entail_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_split_goal_spatial : minPath_entail_wit_11_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11 : minPath_entail_wit_11.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite <- (Znth_indep rows (x + 1) __default__List_Z nil) by lia.
    entailer!.
  - rewrite <- (Znth_indep rows (x + 1) __default__List_Z nil) by lia.
    apply PreH14; lia.
Qed.

Lemma proof_of_minPath_entail_wit_12_1_split_goal_1 : minPath_entail_wit_12_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_1_split_goal_2 : minPath_entail_wit_12_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_1_split_goal_spatial : minPath_entail_wit_12_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_1 : minPath_entail_wit_12_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
  destruct PreH17 as (Hstage & Hx & Hy & Hmin & Hforall & Hcase).
  repeat split; try lia.
  - intros d v Hd Hdir.
    assert (d = 0 \/ d = 1) by lia.
    destruct H as [-> | ->].
    + eapply Hforall; eauto; lia.
    + destruct Hdir as [H0 | [H1 | [H2 | H3]]]; lia.
  - destruct Hcase as [Heq | [d [v [Hd [Hdir Heq]]]]].
    + left; exact Heq.
    + right. exists d, v. repeat split; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_1 : minPath_entail_wit_12_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_2 : minPath_entail_wit_12_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_3 : minPath_entail_wit_12_2_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_4 : minPath_entail_wit_12_2_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_5 : minPath_entail_wit_12_2_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_6 : minPath_entail_wit_12_2_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_7 : minPath_entail_wit_12_2_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_8 : minPath_entail_wit_12_2_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2_split_goal_spatial : minPath_entail_wit_12_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_2 : minPath_entail_wit_12_2.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_1 : minPath_entail_wit_12_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_2 : minPath_entail_wit_12_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_3 : minPath_entail_wit_12_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_4 : minPath_entail_wit_12_3_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_5 : minPath_entail_wit_12_3_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_6 : minPath_entail_wit_12_3_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_7 : minPath_entail_wit_12_3_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_8 : minPath_entail_wit_12_3_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3_split_goal_spatial : minPath_entail_wit_12_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_3 : minPath_entail_wit_12_3.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_13_split_goal_1 : minPath_entail_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_split_goal_spatial : minPath_entail_wit_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13 : minPath_entail_wit_13.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite <- (Znth_indep rows x __default__List_Z nil) by lia.
    entailer!.
  - rewrite <- (Znth_indep rows x __default__List_Z nil) by lia.
    apply PreH14; lia.
Qed.

Lemma proof_of_minPath_entail_wit_14_1_split_goal_1 : minPath_entail_wit_14_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_1_split_goal_2 : minPath_entail_wit_14_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_1_split_goal_spatial : minPath_entail_wit_14_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold checked_neighbor_min_129, dir_neighbor_value_129 in *.
  destruct PreH17 as (Hstage & Hx & Hy & Hmin & Hforall & Hcase).
  repeat split; try lia.
  - intros d v Hd Hdir.
    assert (d = 0 \/ d = 1 \/ d = 2) by lia.
    destruct H as [-> | [-> | ->]].
    + eapply Hforall; eauto; lia.
    + eapply Hforall; eauto; lia.
    + destruct Hdir as [H0 | [H1 | [H2 | H3]]]; lia.
  - destruct Hcase as [Heq | [d [v [Hd [Hdir Heq]]]]].
    + left; exact Heq.
    + right. exists d, v. repeat split; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_1 : minPath_entail_wit_14_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_2 : minPath_entail_wit_14_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_3 : minPath_entail_wit_14_2_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_4 : minPath_entail_wit_14_2_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_5 : minPath_entail_wit_14_2_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_6 : minPath_entail_wit_14_2_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_7 : minPath_entail_wit_14_2_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_8 : minPath_entail_wit_14_2_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2_split_goal_spatial : minPath_entail_wit_14_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_2 : minPath_entail_wit_14_2.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_1 : minPath_entail_wit_14_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_2 : minPath_entail_wit_14_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_3 : minPath_entail_wit_14_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_4 : minPath_entail_wit_14_3_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_5 : minPath_entail_wit_14_3_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_6 : minPath_entail_wit_14_3_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_7 : minPath_entail_wit_14_3_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_8 : minPath_entail_wit_14_3_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3_split_goal_spatial : minPath_entail_wit_14_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_3 : minPath_entail_wit_14_3.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_15_split_goal_1 : minPath_entail_wit_15_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_split_goal_spatial : minPath_entail_wit_15_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15 : minPath_entail_wit_15.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite <- (Znth_indep rows x __default__List_Z nil) by lia.
    entailer!.
  - rewrite <- (Znth_indep rows x __default__List_Z nil) by lia.
    apply PreH14; lia.
Qed.

Lemma proof_of_minPath_entail_wit_16_1_split_goal_1 : minPath_entail_wit_16_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_1_split_goal_2 : minPath_entail_wit_16_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_1_split_goal_spatial : minPath_entail_wit_16_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_1 : minPath_entail_wit_16_1.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_1 : minPath_entail_wit_16_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_2 : minPath_entail_wit_16_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_3 : minPath_entail_wit_16_2_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_4 : minPath_entail_wit_16_2_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_5 : minPath_entail_wit_16_2_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_6 : minPath_entail_wit_16_2_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_7 : minPath_entail_wit_16_2_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_8 : minPath_entail_wit_16_2_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2_split_goal_spatial : minPath_entail_wit_16_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_2 : minPath_entail_wit_16_2.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_1 : minPath_entail_wit_16_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_2 : minPath_entail_wit_16_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_3 : minPath_entail_wit_16_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_4 : minPath_entail_wit_16_3_split_goal_4.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_5 : minPath_entail_wit_16_3_split_goal_5.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_6 : minPath_entail_wit_16_3_split_goal_6.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_7 : minPath_entail_wit_16_3_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_8 : minPath_entail_wit_16_3_split_goal_8.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3_split_goal_spatial : minPath_entail_wit_16_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16_3 : minPath_entail_wit_16_3.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_17_split_goal_1 : minPath_entail_wit_17_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_split_goal_2 : minPath_entail_wit_17_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17 : minPath_entail_wit_17.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_18_1_split_goal_1 : minPath_entail_wit_18_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_18_1 : minPath_entail_wit_18_1.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_18_2_split_goal_1 : minPath_entail_wit_18_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_18_2 : minPath_entail_wit_18_2.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_entail_wit_19 : minPath_entail_wit_19.
Proof.
  pre_process; entailer!; try lia.
Qed.

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof.
  pre_process; entailer!; try lia.
Qed.
