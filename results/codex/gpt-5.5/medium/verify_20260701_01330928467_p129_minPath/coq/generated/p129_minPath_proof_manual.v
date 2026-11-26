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
From SimpleC.EE.CAV.verify_20260701_01330928467_p129_minPath Require Import p129_minPath_goal.
From SimpleC.EE.CAV.verify_20260701_01330928467_p129_minPath Require Import p129_minPath_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.

Lemma proof_of_minPath_safety_wit_9_split_goal_1 : minPath_safety_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_safety_wit_9_split_goal_2 : minPath_safety_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_1_split_goal_1 : minPath_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_1_split_goal_2 : minPath_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_1_split_goal_spatial : minPath_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_2_split_goal_1 : minPath_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_2_split_goal_2 : minPath_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_2_split_goal_spatial : minPath_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre i n_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
        (Znth i rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_1 : minPath_entail_wit_4_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_spatial : minPath_entail_wit_4_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!; try (unfold find_one_scan_state_129, one_pos_z_129; intuition lia).
Qed.

Lemma proof_of_minPath_entail_wit_4_2_split_goal_1 : minPath_entail_wit_4_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_2_split_goal_spatial : minPath_entail_wit_4_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!; try (unfold find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129 in *; intuition try lia; eauto).
  right.
  intros r c Hscan Hval.
  destruct Hscan as [Hr [Hc Hbefore]].
  destruct Hbefore as [Hrlt | [Hreq Hclt]].
  - apply (H r c); auto.
  - assert (Hcj_case: c < j \/ c = j) by lia.
    destruct Hcj_case as [Hcj | Hcj].
    + apply (H r c); auto.
    + subst r c. apply PreH1. exact Hval.
Qed.

Lemma proof_of_minPath_entail_wit_5_split_goal_1 : minPath_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_5_split_goal_2 : minPath_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_5_split_goal_spatial : minPath_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i n_pre row_ptr rows (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!; try (unfold find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129 in *; intuition try lia; eauto).
  right.
  intros r c Hscan Hval.
  destruct Hscan as [Hr [Hc Hbefore]].
  apply (H0 r c); auto.
  destruct Hbefore as [Hrlt | [Hreq Hclt]].
  - repeat split; try lia.
  - repeat split; try lia.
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

Lemma proof_of_minPath_entail_wit_7_split_goal_7 : minPath_entail_wit_7_split_goal_7.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7_split_goal_spatial : minPath_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof.
  pre_process.
  assert (Hi_eq : i = n_pre) by lia.
  unfold find_one_scan_state_129 in PreH27.
  destruct PreH27 as [_ [_ [Hx [Hy [Hone | Hnone]]]]].
  - destruct Hone as [Hox [Hoy Honeq]].
    entailer!.
    + unfold find_one_state_129, one_pos_z_129.
      repeat split; try lia; exact Honeq.
    + unfold one_pos_z_129.
      repeat split; try lia; exact Honeq.
  - exfalso.
    apply (Hnone one_x one_y).
    + unfold scanned_before_129.
      repeat split; try lia.
    + rewrite (Znth_indep rows one_x nil __default__List_Z) by lia.
      exact PreH24.
Qed.

Lemma proof_of_minPath_entail_wit_8_split_goal_1 : minPath_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8_split_goal_2 : minPath_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8_split_goal_spatial : minPath_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Proof.
  pre_process_default.
  prop_apply (IntPtrArray2.full_Zlength grid_pre n_pre rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre (x - 1) n_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows (x - 1) nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth (x - 1) rows __default__List_Z))
      (Znth (x - 1) rows __default__List_Z)) with
      (IntArray.full row_ptr
        (Zlength (Znth (x - 1) rows __default__List_Z))
        (Znth (x - 1) rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_9_1_split_goal_1 : minPath_entail_wit_9_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_1_split_goal_2 : minPath_entail_wit_9_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_1_split_goal_3 : minPath_entail_wit_9_1_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_1_split_goal_spatial : minPath_entail_wit_9_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_1 : minPath_entail_wit_9_1.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_9_2_split_goal_1 : minPath_entail_wit_9_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_2_split_goal_2 : minPath_entail_wit_9_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_2_split_goal_3 : minPath_entail_wit_9_2_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_2_split_goal_spatial : minPath_entail_wit_9_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_2 : minPath_entail_wit_9_2.
Proof.
  pre_process_default.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre (x - 1) n_pre row_ptr rows (Znth (x - 1) rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth (x - 1) rows nil)) (Znth (x - 1) rows nil)) with
    (IntArray.full row_ptr (Zlength (Znth (x - 1) rows nil))
      (Znth (x - 1) rows nil)) in Hmerge.
  assert (Hbound : 0 <= x - 1 < n_pre) by lia.
  specialize (Hmerge Hbound).
  rewrite sizeof_ptr.
  sep_apply_L
    (cons ((grid_pre + (x - 1) * 4) # Ptr |-> row_ptr)
      (cons (IntArray.full row_ptr (Zlength (Znth (x - 1) rows nil))
        (Znth (x - 1) rows nil))
      (cons (IntPtrArray2.missing_i grid_pre n_pre (x - 1) row_ptr rows) nil)))
    Hmerge.
  rewrite replace_Znth_Znth by lia.
  entailer!;
    try (unfold one_pos_z_129, checked_neighbor_min_129,
      dir_neighbor_value_129 in *; simpl in *; intuition try lia; eauto);
    try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_9_3_split_goal_1 : minPath_entail_wit_9_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_3_split_goal_2 : minPath_entail_wit_9_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_3_split_goal_3 : minPath_entail_wit_9_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_3_split_goal_spatial : minPath_entail_wit_9_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_3 : minPath_entail_wit_9_3.
Proof.
  pre_process_default.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre (x - 1) n_pre row_ptr rows (Znth (x - 1) rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth (x - 1) rows nil)) (Znth (x - 1) rows nil)) with
    (IntArray.full row_ptr (Zlength (Znth (x - 1) rows nil))
      (Znth (x - 1) rows nil)) in Hmerge.
  assert (Hbound : 0 <= x - 1 < n_pre) by lia.
  specialize (Hmerge Hbound).
  rewrite sizeof_ptr.
  sep_apply_L
    (cons ((grid_pre + (x - 1) * 4) # Ptr |-> row_ptr)
      (cons (IntArray.full row_ptr (Zlength (Znth (x - 1) rows nil))
        (Znth (x - 1) rows nil))
      (cons (IntPtrArray2.missing_i grid_pre n_pre (x - 1) row_ptr rows) nil)))
    Hmerge.
  rewrite replace_Znth_Znth by lia.
  assert (Hrowidx : 0 <= x - 1 < Zlength rows).
  {
    split; [lia|].
    destruct (Z_lt_ge_dec (x - 1) (Zlength rows)) as [Hlt | Hge]; [lia|].
    exfalso.
    unfold Znth in PreH19.
    assert (Hover : (Datatypes.length rows <= Z.to_nat (x - 1))%nat).
    {
      rewrite Zlength_correct in Hge.
      apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite nth_overflow in PreH19 by exact Hover.
    change (Zlength (@nil Z)) with 0 in PreH19; lia.
  }
  entailer!.
  - unfold checked_neighbor_min_129, dir_neighbor_value_129.
    repeat split; try lia.
    + rewrite (Znth_indep rows (x - 1) nil __default__List_Z) by lia.
      assert (Hrange : ((0 <= x - 1 /\ x - 1 < n_pre) /\ 0 <= y) /\ y < n_pre) by lia.
      pose proof (PreH21 (x - 1) y Hrange) as [Hlo _].
      exact Hlo.
    + right.
      exists 0, (Znth y (Znth (x - 1) rows nil) 0).
      repeat split; try lia.
  - rewrite (Znth_indep rows (x - 1) nil __default__List_Z) by lia.
    assert (Hrange : ((0 <= x - 1 /\ x - 1 < n_pre) /\ 0 <= y) /\ y < n_pre) by lia.
    pose proof (PreH21 (x - 1) y Hrange) as [Hlo _].
    exact Hlo.
Qed. 

Lemma proof_of_minPath_entail_wit_10_split_goal_1 : minPath_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_split_goal_2 : minPath_entail_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10_split_goal_spatial : minPath_entail_wit_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_10 : minPath_entail_wit_10.
Proof.
  pre_process_default.
  prop_apply (IntPtrArray2.full_Zlength grid_pre n_pre rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre (x + 1) n_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows (x + 1) nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth (x + 1) rows __default__List_Z))
      (Znth (x + 1) rows __default__List_Z)) with
      (IntArray.full row_ptr
        (Zlength (Znth (x + 1) rows __default__List_Z))
        (Znth (x + 1) rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed. 

Lemma proof_of_minPath_entail_wit_11_1_split_goal_1 : minPath_entail_wit_11_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_1_split_goal_2 : minPath_entail_wit_11_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_1_split_goal_spatial : minPath_entail_wit_11_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Proof.
  pre_process; entailer!.
  unfold checked_neighbor_min_129 in *.
  destruct PreH20 as [Hs [Hx [Hy [Hmin [Hall Hsrc]]]]].
  repeat split; try lia.
  - intros d v Hd Hdir.
    assert (Hdcase : d < 1 \/ d = 1) by lia.
    destruct Hdcase as [Hdlt | Hdeq].
    + apply (Hall d v); try lia; exact Hdir.
    + subst d.
      unfold dir_neighbor_value_129 in Hdir.
      destruct Hdir as [[Hd0 _] | [[_ [_ [Hxp _]]] | [[Hd2 _] | [Hd3 _]]]]; lia.
  - destruct Hsrc as [Hsrc | [d [v [Hd [Hdir Hv]]]]].
    + left; exact Hsrc.
    + right; exists d, v; repeat split; try lia; auto.
Qed. 

Lemma proof_of_minPath_entail_wit_11_2_split_goal_1 : minPath_entail_wit_11_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_2_split_goal_2 : minPath_entail_wit_11_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_2_split_goal_spatial : minPath_entail_wit_11_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_11_3_split_goal_1 : minPath_entail_wit_11_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3_split_goal_2 : minPath_entail_wit_11_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3_split_goal_3 : minPath_entail_wit_11_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3_split_goal_spatial : minPath_entail_wit_11_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_12_split_goal_1 : minPath_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_split_goal_2 : minPath_entail_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12_split_goal_spatial : minPath_entail_wit_12_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_13_1_split_goal_1 : minPath_entail_wit_13_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_1_split_goal_2 : minPath_entail_wit_13_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_1_split_goal_spatial : minPath_entail_wit_13_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_13_2_split_goal_1 : minPath_entail_wit_13_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_2_split_goal_2 : minPath_entail_wit_13_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_2_split_goal_spatial : minPath_entail_wit_13_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_13_3_split_goal_1 : minPath_entail_wit_13_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3_split_goal_2 : minPath_entail_wit_13_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3_split_goal_3 : minPath_entail_wit_13_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3_split_goal_spatial : minPath_entail_wit_13_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3 : minPath_entail_wit_13_3.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_14_split_goal_1 : minPath_entail_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_split_goal_2 : minPath_entail_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14_split_goal_spatial : minPath_entail_wit_14_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_14 : minPath_entail_wit_14.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_15_1_split_goal_1 : minPath_entail_wit_15_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_1_split_goal_2 : minPath_entail_wit_15_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_1_split_goal_spatial : minPath_entail_wit_15_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_15_2_split_goal_1 : minPath_entail_wit_15_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_2_split_goal_2 : minPath_entail_wit_15_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_2_split_goal_spatial : minPath_entail_wit_15_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_15_3_split_goal_1 : minPath_entail_wit_15_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3_split_goal_2 : minPath_entail_wit_15_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3_split_goal_3 : minPath_entail_wit_15_3_split_goal_3.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3_split_goal_spatial : minPath_entail_wit_15_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3 : minPath_entail_wit_15_3.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_16_split_goal_1 : minPath_entail_wit_16_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_16 : minPath_entail_wit_16.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_1 : minPath_entail_wit_17_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_1 : minPath_entail_wit_17_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_2 : minPath_entail_wit_17_2.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof.
  pre_process; entailer!; try (unfold find_one_scan_state_129, find_one_state_129, one_pos_z_129, no_one_before_129, scanned_before_129, output_prefix_129, checked_neighbor_min_129, dir_neighbor_value_129, min_neighbor_state_129, neighbor_min_z_129, output_value_129 in *; simpl in *; intuition try lia; eauto); try lia.
Qed. 
