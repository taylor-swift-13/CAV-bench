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
From SimpleC.EE.CAV.verify_20260627_11242513887_p129_minPath Require Import p129_minPath_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  right.
  intros.
  assert (Hscan : find_one_scan_state_129 rows n_pre 0 0 0 0).
  {
    unfold find_one_scan_state_129, no_one_before_129, scanned_before_129.
    repeat split; try lia.
    right.
    intros r c Hbefore.
    destruct Hbefore as [[? ?] [[? ?] ?]].
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof.
  left.
  intros.
  prop_apply (IntPtrArray2.full_Zlength grid_pre n_pre rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre i n_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z))
      with (IntArray.full row_ptr
        (Zlength (Znth i rows __default__List_Z))
        (Znth i rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof.
  right.
  intros.
  assert (Hfound : find_one_scan_state_129 rows n_pre i (j + 1) i j).
  {
    unfold find_one_scan_state_129, one_pos_z_129.
    repeat split; try lia.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof.
  right.
  intros.
  assert (Hstep : find_one_scan_state_129 rows n_pre i (j + 1) x y).
  {
    eapply find_one_scan_state_step_not_one_129; eauto; lia.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Proof.
  right.
  intros.
  assert (Hscan : find_one_scan_state_129 rows n_pre (i + 1) 0 x y).
  {
    eapply find_one_scan_state_finish_row_129; eauto; lia.
  }
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i n_pre row_ptr rows (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Proof.
  right.
  intros.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof.
  right.
  intros.
  assert (i = n_pre) by lia.
  subst i.
  assert (Hstate : find_one_state_129 rows n_pre n_pre 0 x y).
  {
    eapply (find_one_scan_state_found_129
      rows n_pre n_pre x y one_x one_y __default__List_Z); eauto; lia.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Proof.
  right.
  intros.
  assert (Hchecked : checked_neighbor_min_129 rows n_pre x y 0 (n_pre * n_pre)).
  {
    apply checked_neighbor_min_init_129; auto.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Proof.
  right.
  intros.
  assert (Hchecked : checked_neighbor_min_129 rows n_pre x y 1 min).
  {
    eapply (checked_neighbor_min_step_keep_129 rows n_pre x y 0 min
      (Znth y (Znth (x - 1) rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      left.
      repeat split; lia.
    - lia.
  }
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre (x - 1) n_pre row_ptr rows (Znth (x - 1) rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth (x - 1) rows __default__List_Z))
    (Znth (x - 1) rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth (x - 1) rows __default__List_Z))
      (Znth (x - 1) rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows (x - 1) nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Proof.
  right.
  intros.
  assert (Hval :
    1 <= Znth y (Znth (x - 1) rows nil) 0 <= n_pre * n_pre).
  {
    rewrite (Znth_indep rows (x - 1) nil __default__List_Z) by lia.
    apply PreH17; lia.
  }
  assert (Hchecked :
    checked_neighbor_min_129 rows n_pre x y 1
      (Znth y (Znth (x - 1) rows nil) 0)).
  {
    eapply (checked_neighbor_min_step_update_129 rows n_pre x y 0 min
      (Znth y (Znth (x - 1) rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      left.
      repeat split; lia.
    - exact PreH1.
    - exact Hval.
  }
  rewrite (Znth_indep rows (x - 1) nil __default__List_Z) in Hval by lia.
  rewrite (Znth_indep rows (x - 1) nil __default__List_Z) in Hchecked by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre (x - 1) n_pre row_ptr rows (Znth (x - 1) rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth (x - 1) rows __default__List_Z))
    (Znth (x - 1) rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth (x - 1) rows __default__List_Z))
      (Znth (x - 1) rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows (x - 1) nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_12_1 : minPath_entail_wit_12_1.
Proof.
  right.
  intros.
  assert (Hchecked : checked_neighbor_min_129 rows n_pre x y 2 min).
  {
    eapply (checked_neighbor_min_step_keep_129 rows n_pre x y 1 min
      (Znth y (Znth (x + 1) rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      right; left.
      repeat split; lia.
    - lia.
  }
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre (x + 1) n_pre row_ptr rows (Znth (x + 1) rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth (x + 1) rows __default__List_Z))
    (Znth (x + 1) rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth (x + 1) rows __default__List_Z))
      (Znth (x + 1) rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows (x + 1) nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_12_2 : minPath_entail_wit_12_2.
Proof.
  right.
  intros.
  assert (Hval :
    1 <= Znth y (Znth (x + 1) rows nil) 0 <= n_pre * n_pre).
  {
    rewrite (Znth_indep rows (x + 1) nil __default__List_Z) by lia.
    apply PreH17; lia.
  }
  assert (Hchecked :
    checked_neighbor_min_129 rows n_pre x y 2
      (Znth y (Znth (x + 1) rows nil) 0)).
  {
    eapply (checked_neighbor_min_step_update_129 rows n_pre x y 1 min
      (Znth y (Znth (x + 1) rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      right; left.
      repeat split; lia.
    - exact PreH1.
    - exact Hval.
  }
  rewrite (Znth_indep rows (x + 1) nil __default__List_Z) in Hval by lia.
  rewrite (Znth_indep rows (x + 1) nil __default__List_Z) in Hchecked by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre (x + 1) n_pre row_ptr rows (Znth (x + 1) rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth (x + 1) rows __default__List_Z))
    (Znth (x + 1) rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth (x + 1) rows __default__List_Z))
      (Znth (x + 1) rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows (x + 1) nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Proof.
  right.
  intros.
  assert (Hchecked : checked_neighbor_min_129 rows n_pre x y 3 min).
  {
    eapply (checked_neighbor_min_step_keep_129 rows n_pre x y 2 min
      (Znth (y - 1) (Znth x rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      right; right; left.
      repeat split; lia.
    - lia.
  }
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre x n_pre row_ptr rows (Znth x rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth x rows __default__List_Z))
    (Znth x rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows x nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_14_2 : minPath_entail_wit_14_2.
Proof.
  right.
  intros.
  assert (Hval :
    1 <= Znth (y - 1) (Znth x rows nil) 0 <= n_pre * n_pre).
  {
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    apply PreH17; lia.
  }
  assert (Hchecked :
    checked_neighbor_min_129 rows n_pre x y 3
      (Znth (y - 1) (Znth x rows nil) 0)).
  {
    eapply (checked_neighbor_min_step_update_129 rows n_pre x y 2 min
      (Znth (y - 1) (Znth x rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      right; right; left.
      repeat split; lia.
    - exact PreH1.
    - exact Hval.
  }
  rewrite (Znth_indep rows x nil __default__List_Z) in Hval by lia.
  rewrite (Znth_indep rows x nil __default__List_Z) in Hchecked by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre x n_pre row_ptr rows (Znth x rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth x rows __default__List_Z))
    (Znth x rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows x nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_16_1 : minPath_entail_wit_16_1.
Proof.
  right.
  intros.
  assert (Hchecked : checked_neighbor_min_129 rows n_pre x y 4 min).
  {
    eapply (checked_neighbor_min_step_keep_129 rows n_pre x y 3 min
      (Znth (y + 1) (Znth x rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      right; right; right.
      repeat split; lia.
    - lia.
  }
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre x n_pre row_ptr rows (Znth x rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth x rows __default__List_Z))
    (Znth x rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows x nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_16_2 : minPath_entail_wit_16_2.
Proof.
  right.
  intros.
  assert (Hval :
    1 <= Znth (y + 1) (Znth x rows nil) 0 <= n_pre * n_pre).
  {
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    apply PreH17; lia.
  }
  assert (Hchecked :
    checked_neighbor_min_129 rows n_pre x y 4
      (Znth (y + 1) (Znth x rows nil) 0)).
  {
    eapply (checked_neighbor_min_step_update_129 rows n_pre x y 3 min
      (Znth (y + 1) (Znth x rows nil) 0)).
    - lia.
    - exact PreH20.
    - unfold dir_neighbor_value_129.
      right; right; right.
      repeat split; lia.
    - exact PreH1.
    - exact Hval.
  }
  rewrite (Znth_indep rows x nil __default__List_Z) in Hval by lia.
  rewrite (Znth_indep rows x nil __default__List_Z) in Hchecked by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre x n_pre row_ptr rows (Znth x rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth x rows __default__List_Z))
    (Znth x rows __default__List_Z))
    with (IntArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) in Hmerge.
  rewrite (Znth_indep rows x nil __default__List_Z) by lia.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Proof.
  right.
  intros.
  assert (Hrow_nil :
    forall r : Z, 0 <= r < n_pre -> Zlength (Znth r rows nil) = n_pre).
  {
    intros r Hr.
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH12; lia.
  }
  assert (Hrange_nil :
    forall r c : Z,
      0 <= r < n_pre ->
      0 <= c < n_pre ->
      1 <= Znth c (Znth r rows nil) 0 <= n_pre * n_pre).
  {
    intros r c Hr Hc.
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH13; lia.
  }
  assert (Hchecked4 : checked_neighbor_min_129 rows n_pre x y 4 min).
  {
    eapply (checked_neighbor_min_step_absent_129 rows n_pre x y 3 min).
    - lia.
    - exact PreH15.
    - intros v Hdir.
      unfold dir_neighbor_value_129 in Hdir.
      repeat match type of Hdir with
      | _ \/ _ => destruct Hdir
      | _ /\ _ => destruct Hdir
      end; subst; lia.
  }
  assert (Hmin : min_neighbor_state_129 rows n_pre x y min).
  {
    unfold min_neighbor_state_129.
    split; [exact Hchecked4 |].
    eapply checked_neighbor_min_to_spec_129; eauto.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_17_2 : minPath_entail_wit_17_2.
Proof.
  right.
  intros.
  assert (Hrow_nil :
    forall r : Z, 0 <= r < n_pre -> Zlength (Znth r rows nil) = n_pre).
  {
    intros r Hr.
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH11; lia.
  }
  assert (Hrange_nil :
    forall r c : Z,
      0 <= r < n_pre ->
      0 <= c < n_pre ->
      1 <= Znth c (Znth r rows nil) 0 <= n_pre * n_pre).
  {
    intros r c Hr Hc.
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH12; lia.
  }
  assert (Hmin : min_neighbor_state_129 rows n_pre x y min).
  {
    unfold min_neighbor_state_129.
    split; [exact PreH14 |].
    eapply checked_neighbor_min_to_spec_129; eauto.
  }
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Proof.
  pre_process_default.
  pose proof PreH14 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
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
      (IntArray.full row_ptr (Zlength (Znth (x - 1) rows __default__List_Z))
        (Znth (x - 1) rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Proof.
  pre_process_default.
  assert (Habsent : forall v, ~ dir_neighbor_value_129 rows n_pre x y 0 v).
  {
    intros v Hdir.
    unfold dir_neighbor_value_129 in Hdir.
    repeat
      match goal with
      | H : _ \/ _ |- _ => destruct H as [H | H]
      | H : _ /\ _ |- _ => destruct H as [? H]
      end; lia.
  }
  pose proof (checked_neighbor_min_step_absent_129
    rows n_pre x y 0 min ltac:(lia) PreH16 Habsent) as Hchecked.
  pose proof PreH15 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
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
      (IntArray.full row_ptr (Zlength (Znth (x + 1) rows __default__List_Z))
        (Znth (x + 1) rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Proof.
  pre_process_default.
  pose proof PreH14 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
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
      (IntArray.full row_ptr (Zlength (Znth (x + 1) rows __default__List_Z))
        (Znth (x + 1) rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Proof.
  pre_process_default.
  assert (Habsent : forall v, ~ dir_neighbor_value_129 rows n_pre x y 1 v).
  {
    intros v Hdir.
    unfold dir_neighbor_value_129 in Hdir.
    repeat
      match goal with
      | H : _ \/ _ |- _ => destruct H as [H | H]
      | H : _ /\ _ |- _ => destruct H as [? H]
      end; lia.
  }
  pose proof (checked_neighbor_min_step_absent_129
    rows n_pre x y 1 min ltac:(lia) PreH16 Habsent) as Hchecked.
  pose proof PreH15 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre x n_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth x rows __default__List_Z))
        (Znth x rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Proof.
  pre_process_default.
  pose proof PreH14 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre x n_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth x rows __default__List_Z))
        (Znth x rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Proof.
  pre_process_default.
  assert (Habsent1 : forall v, ~ dir_neighbor_value_129 rows n_pre x y 1 v).
  {
    intros v Hdir; unfold dir_neighbor_value_129 in Hdir.
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H as [H | H]
    | H : _ /\ _ |- _ => destruct H as [? H]
    end; lia.
  }
  pose proof (checked_neighbor_min_step_absent_129
    rows n_pre x y 1 min ltac:(lia) PreH17 Habsent1) as Hchecked2.
  assert (Habsent2 : forall v, ~ dir_neighbor_value_129 rows n_pre x y 2 v).
  {
    intros v Hdir; unfold dir_neighbor_value_129 in Hdir.
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H as [H | H]
    | H : _ /\ _ |- _ => destruct H as [? H]
    end; lia.
  }
  pose proof (checked_neighbor_min_step_absent_129
    rows n_pre x y 2 min ltac:(lia) Hchecked2 Habsent2) as Hchecked.
  pose proof PreH16 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre x n_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth x rows __default__List_Z))
        (Znth x rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Proof.
  pre_process_default.
  assert (Habsent : forall v, ~ dir_neighbor_value_129 rows n_pre x y 2 v).
  {
    intros v Hdir; unfold dir_neighbor_value_129 in Hdir.
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H as [H | H]
    | H : _ /\ _ |- _ => destruct H as [? H]
    end; lia.
  }
  pose proof (checked_neighbor_min_step_absent_129
    rows n_pre x y 2 min ltac:(lia) PreH16 Habsent) as Hchecked.
  pose proof PreH15 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre x n_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth x rows __default__List_Z))
        (Znth x rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_15_3 : minPath_entail_wit_15_3.
Proof.
  pre_process_default.
  pose proof PreH14 as Hfind.
  unfold find_one_state_129, one_pos_z_129 in Hfind.
  destruct Hfind as [_ [_ [[Hx0 Hxn] [[Hy0 Hyn] _]]]].
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre x n_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows x nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth x rows __default__List_Z))
      (Znth x rows __default__List_Z)) with
      (IntArray.full row_ptr (Zlength (Znth x rows __default__List_Z))
        (Znth x rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Proof.
  pre_process_default.
  Exists (@nil Z).
  sep_apply IntArray.undef_full_to_undef_seg.
  rewrite IntArray.seg_empty.
  unfold output_prefix_129.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_19_1 : minPath_entail_wit_19_1.
Proof.
  pre_process_default.
  Exists (output_l_2 ++ 1 :: nil).
  assert (Hval : 1 = output_value_129 t min).
  {
    assert (Hmod : t mod 2 = 0).
    {
      rewrite <- Z.rem_mod_nonneg; lia.
    }
    unfold output_value_129.
    rewrite Zeven_mod.
    rewrite Hmod.
    reflexivity.
  }
  pose proof (output_prefix_snoc_129
    k_pre min t output_l_2 1 PreH14 ltac:(lia) Hval) as Hprefix.
  entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_19_2 : minPath_entail_wit_19_2.
Proof.
  pre_process_default.
  Exists (output_l_2 ++ min :: nil).
  assert (Hmod : t mod 2 = 1).
  {
    pose proof (Z.mod_pos_bound t 2 ltac:(lia)).
    assert (t mod 2 <> 0).
    {
      intro Hzero.
      apply PreH1.
      rewrite Z.rem_mod_nonneg by lia.
      exact Hzero.
    }
    lia.
  }
  assert (Hval : min = output_value_129 t min).
  {
    unfold output_value_129.
    rewrite Zeven_mod.
    rewrite Hmod.
    reflexivity.
  }
  pose proof (output_prefix_snoc_129
    k_pre min t output_l_2 min PreH14 ltac:(lia) Hval) as Hprefix.
  entailer!.
Qed.

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof.
  pre_process_default.
  - assert (Ht_eq : t = k_pre) by lia.
    subst t.
    pose proof (min_neighbor_output_spec_129
      rows n_pre x y min k_pre output_l_2 ltac:(lia) PreH12 PreH13)
      as Hspec.
    Exists data_2 output_l_2 min.
    rewrite (IntArray.undef_seg_empty data_2 k_pre).
    sep_apply (IntArray.seg_to_full data_2 0 k_pre output_l_2).
    replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
    replace (k_pre - 0) with k_pre by lia.
    entailer!.
Qed.
