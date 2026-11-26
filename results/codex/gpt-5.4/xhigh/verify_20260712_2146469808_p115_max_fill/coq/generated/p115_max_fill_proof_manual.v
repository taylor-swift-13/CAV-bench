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
From SimpleC.EE.CAV.verify_20260712_2146469808_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260712_2146469808_p115_max_fill Require Import p115_max_fill_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p115_max_fill.
Local Open Scope sac.

Lemma proof_of_max_fill_safety_wit_6_split_goal_1 : max_fill_safety_wit_6_split_goal_1.
Proof.
  pre_process_default; entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH14 i j ltac:(repeat split; lia)).
  lia.
Qed.

Lemma proof_of_max_fill_safety_wit_6_split_goal_2 : max_fill_safety_wit_6_split_goal_2.
Proof.
  pre_process_default; entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH14 i j ltac:(repeat split; lia)).
  lia.
Qed.

Lemma proof_of_max_fill_safety_wit_6 : max_fill_safety_wit_6.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_1 : max_fill_safety_wit_8_split_goal_1.
Proof.
  pre_process_default; entailer!.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_2 : max_fill_safety_wit_8_split_goal_2.
Proof.
  pre_process_default; entailer!.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_1 : max_fill_safety_wit_9_split_goal_1.
Proof.
  pre_process_default; entailer!.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_2 : max_fill_safety_wit_9_split_goal_2.
Proof.
  pre_process_default; entailer!.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_1_split_goal_1 : max_fill_entail_wit_1_split_goal_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_1_split_goal_2 : max_fill_entail_wit_1_split_goal_2.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof.
  pre_process_default; entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  apply PreH11.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_2 : max_fill_entail_wit_2_split_goal_2.
Proof.
  pre_process_default; entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_spatial : max_fill_entail_wit_2_split_goal_spatial.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    grid_pre i grid_rows_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) with
      (IntArray.full row_ptr
        (Zlength (Znth i rows __default__List_Z))
        (Znth i rows __default__List_Z)).
    entailer!.
    rewrite sizeof_ptr.
    cancel.
Qed.

Lemma proof_of_max_fill_entail_wit_3_split_goal_1 : max_fill_entail_wit_3_split_goal_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_3_split_goal_2 : max_fill_entail_wit_3_split_goal_2.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_1 : max_fill_entail_wit_4_split_goal_1.
Proof.
  pre_process_default; entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  assert (0 <= Znth j (Znth i rows __default__List_Z) 0 <= 1) as Hcell.
  { apply PreH14. repeat split; lia. }
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_2 : max_fill_entail_wit_4_split_goal_2.
Proof.
  pre_process_default; entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  assert (0 <= Znth j (Znth i rows __default__List_Z) 0 <= 1) as Hcell.
  { apply PreH14. repeat split; lia. }
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_3 : max_fill_entail_wit_4_split_goal_3.
Proof.
  pre_process_default; entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  rewrite (Znth_indep rows i nil __default__List_Z) in PreH19 by lia.
  assert (Hsum_app: forall l1 l2, sum_z (l1 ++ l2) = sum_z l1 + sum_z l2).
  { intros l1 l2; induction l1 as [|x l1 IH]; simpl; lia. }
  set (row := Znth i rows __default__List_Z).
  rewrite PreH19.
  unfold row_sum_prefix_z.
  set (n := Z.to_nat j).
  assert (Hjnat: Z.to_nat (j + 1) = S n).
  { subst n. rewrite Z2Nat.inj_add by lia. simpl. lia. }
  replace (Znth j row 0) with (nth n row 0).
  2:{ subst n row. unfold Znth. reflexivity. }
  assert (Hnlt: (n < length row)%nat).
  {
    subst n row.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    pose proof (PreH13 i ltac:(lia)) as Hlen.
    lia.
  }
  rewrite Hjnat.
  assert (Hprefix: firstn (S n) row = firstn n row ++ nth n row 0 :: nil).
  {
    pose proof (@nth_error_nth' Z row n 0 Hnlt) as Hnth.
    pose proof (firstn_skipn_middle n row Hnth) as Hmid.
    rewrite <- Hmid at 1.
    replace (S n) with (length (firstn n row) + 1)%nat.
    2:{ rewrite firstn_length_le by lia. lia. }
    rewrite firstn_app_2.
    simpl.
    reflexivity.
  }
  rewrite Hprefix.
  rewrite Hsum_app.
  simpl.
  subst row.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  rewrite (Znth_indep rows i nil __default__List_Z) in PreH15 by lia.
  rewrite (Znth_indep rows i nil __default__List_Z) in PreH19 by lia.
  pose proof (PreH14 i j ltac:(repeat split; lia)).
  Exists row_ptr_2.
  entailer!.
  assert (Hsum_app: forall l1 l2, sum_z (l1 ++ l2) = sum_z l1 + sum_z l2).
  { intros l1 l2; induction l1 as [|x l1 IH]; simpl; lia. }
  set (row := Znth i rows __default__List_Z).
  rewrite PreH19.
  unfold row_sum_prefix_z.
  set (n := Z.to_nat j).
  assert (Hjnat: Z.to_nat (j + 1) = S n).
  { subst n. rewrite Z2Nat.inj_add by lia. simpl. lia. }
  replace (Znth j row 0) with (nth n row 0).
  2:{ subst n row. unfold Znth. reflexivity. }
  assert (Hnlt: (n < length row)%nat).
  {
    subst n row.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    pose proof (PreH13 i ltac:(lia)) as Hlen.
    lia.
  }
  rewrite Hjnat.
  assert (Hprefix: firstn (S n) row = firstn n row ++ nth n row 0 :: nil).
  {
    pose proof (@nth_error_nth' Z row n 0 Hnlt) as Hnth.
    pose proof (firstn_skipn_middle n row Hnth) as Hmid.
    rewrite <- Hmid at 1.
    replace (S n) with (length (firstn n row) + 1)%nat.
    2:{ rewrite firstn_length_le by lia. lia. }
    rewrite firstn_app_2.
    simpl.
    reflexivity.
  }
  rewrite Hprefix.
  rewrite Hsum_app.
  simpl.
  subst row.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_1 : max_fill_entail_wit_5_split_goal_1.
Proof.
  pre_process_default; entailer!.
  assert (j = grid_cols_pre) by lia.
  subst j.
  exact PreH19.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_2 : max_fill_entail_wit_5_split_goal_2.
Proof.
  pre_process_default; entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_spatial : max_fill_entail_wit_5_split_goal_spatial.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  rewrite (Znth_indep rows i nil __default__List_Z) in PreH19 by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i grid_rows_pre row_ptr rows
    (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  rewrite (Znth_indep rows i nil __default__List_Z) in PreH19 by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i grid_rows_pre row_ptr rows
    (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr
      (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  assert (j = grid_cols_pre) by lia.
  subst j.
  exact PreH19.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof.
  pre_process_default; entailer!.
  assert (Hsum0 : sum = 0) by lia.
  assert (Hrowfull :
    row_sum_prefix_z (Znth i rows nil) grid_cols_pre = sum_z (Znth i rows nil)).
  {
    unfold row_sum_prefix_z.
    assert (Hlen_nat : Z.to_nat grid_cols_pre = length (Znth i rows nil)).
    {
      apply Nat2Z.inj.
      rewrite <- Zlength_correct.
      rewrite Z2Nat.id by lia.
      rewrite PreH13.
      lia.
    }
    rewrite Hlen_nat.
    rewrite firstn_all.
    reflexivity.
  }
  assert (Hsumrow : sum = sum_z (Znth i rows nil)).
  { rewrite PreH17. exact Hrowfull. }
  assert (Htrip0 : row_trip_z (Znth i rows nil) capacity_pre = 0).
  {
    unfold row_trip_z.
    rewrite <- Hsumrow.
    rewrite Hsum0.
    reflexivity.
  }
  assert (Hstep :
    trips_prefix_z rows (i + 1) capacity_pre =
    trips_prefix_z rows i capacity_pre + row_trip_z (Znth i rows nil) capacity_pre).
  {
    unfold trips_prefix_z.
    set (n := Z.to_nat i).
    assert (Hnlt : (n < length rows)%nat).
    {
      subst n.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      lia.
    }
    assert (Hincr : Z.to_nat (i + 1) = S n).
    { subst n. rewrite Z2Nat.inj_add by lia. simpl. lia. }
    pose proof (firstn_skipSn (@nil Z) n rows Hnlt) as Hsplit.
    rewrite Hincr.
    rewrite Hsplit at 1.
    replace (S n) with (length (firstn n rows) + 1)%nat.
    2:{ rewrite firstn_length_le by lia. lia. }
    rewrite firstn_app_2.
    simpl.
    rewrite map_app.
    simpl.
    rewrite fold_left_app.
    simpl.
    subst n.
    unfold Znth.
    reflexivity.
  }
  rewrite PreH14.
  rewrite Hstep.
  rewrite Htrip0.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_3 : max_fill_entail_wit_6_1_split_goal_3.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  pre_process_default; entailer!.
  assert (Hsum0 : sum = 0) by lia.
  assert (Hrowfull :
    row_sum_prefix_z (Znth i rows nil) grid_cols_pre = sum_z (Znth i rows nil)).
  {
    unfold row_sum_prefix_z.
    assert (Hlen_nat : Z.to_nat grid_cols_pre = length (Znth i rows nil)).
    {
      apply Nat2Z.inj.
      rewrite <- Zlength_correct.
      rewrite Z2Nat.id by lia.
      rewrite PreH13.
      lia.
    }
    rewrite Hlen_nat.
    rewrite firstn_all.
    reflexivity.
  }
  assert (Hsumrow : sum = sum_z (Znth i rows nil)).
  { rewrite PreH17. exact Hrowfull. }
  assert (Htrip0 : row_trip_z (Znth i rows nil) capacity_pre = 0).
  {
    unfold row_trip_z.
    rewrite <- Hsumrow.
    rewrite Hsum0.
    reflexivity.
  }
  assert (Hstep :
    trips_prefix_z rows (i + 1) capacity_pre =
    trips_prefix_z rows i capacity_pre + row_trip_z (Znth i rows nil) capacity_pre).
  {
    unfold trips_prefix_z.
    set (n := Z.to_nat i).
    assert (Hnlt : (n < length rows)%nat).
    {
      subst n.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      lia.
    }
    assert (Hincr : Z.to_nat (i + 1) = S n).
    { subst n. rewrite Z2Nat.inj_add by lia. simpl. lia. }
    pose proof (firstn_skipSn (@nil Z) n rows Hnlt) as Hsplit.
    rewrite Hincr.
    rewrite Hsplit at 1.
    replace (S n) with (length (firstn n rows) + 1)%nat.
    2:{ rewrite firstn_length_le by lia. lia. }
    rewrite firstn_app_2.
    simpl.
    rewrite map_app.
    simpl.
    rewrite fold_left_app.
    simpl.
    subst n.
    unfold Znth.
    reflexivity.
  }
  rewrite PreH14.
  rewrite Hstep.
  rewrite Htrip0.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof.
  pre_process_default; entailer!.
  assert (Hrowfull :
    row_sum_prefix_z (Znth i rows nil) grid_cols_pre = sum_z (Znth i rows nil)).
  {
    unfold row_sum_prefix_z.
    assert (Hlen_nat : Z.to_nat grid_cols_pre = length (Znth i rows nil)).
    {
      apply Nat2Z.inj.
      rewrite <- Zlength_correct.
      rewrite Z2Nat.id by lia.
      rewrite PreH13.
      lia.
    }
    rewrite Hlen_nat.
    rewrite firstn_all.
    reflexivity.
  }
  assert (Hsumrow : sum = sum_z (Znth i rows nil)).
  { rewrite PreH17. exact Hrowfull. }
  assert (Htrip :
    row_trip_z (Znth i rows nil) capacity_pre =
    Z.quot (sum - 1) capacity_pre + 1).
  {
    unfold row_trip_z.
    rewrite <- Hsumrow.
    destruct (Z.eqb_spec sum 0); lia.
  }
  assert (Hstep :
    trips_prefix_z rows (i + 1) capacity_pre =
    trips_prefix_z rows i capacity_pre + row_trip_z (Znth i rows nil) capacity_pre).
  {
    unfold trips_prefix_z.
    set (n := Z.to_nat i).
    assert (Hnlt : (n < length rows)%nat).
    {
      subst n.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      lia.
    }
    assert (Hincr : Z.to_nat (i + 1) = S n).
    { subst n. rewrite Z2Nat.inj_add by lia. simpl. lia. }
    pose proof (firstn_skipSn (@nil Z) n rows Hnlt) as Hsplit.
    rewrite Hincr.
    rewrite Hsplit at 1.
    replace (S n) with (length (firstn n rows) + 1)%nat.
    2:{ rewrite firstn_length_le by lia. lia. }
    rewrite firstn_app_2.
    simpl.
    rewrite map_app.
    simpl.
    rewrite fold_left_app.
    simpl.
    subst n.
    unfold Znth.
    reflexivity.
  }
  rewrite PreH14.
  rewrite <- Htrip.
  rewrite <- Hstep.
  reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_4 : max_fill_entail_wit_6_2_split_goal_4.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process_default; entailer!.
  - assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) as Hquot.
    {
      split.
      + apply Z.quot_pos; lia.
      + apply Z.quot_le_upper_bound; nia.
    }
    nia.
  - assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) as Hquot.
    {
      split.
      + apply Z.quot_pos; lia.
      + apply Z.quot_le_upper_bound; nia.
    }
    nia.
  - assert (Hrowfull :
      row_sum_prefix_z (Znth i rows nil) grid_cols_pre = sum_z (Znth i rows nil)).
    {
      unfold row_sum_prefix_z.
      assert (Hlen_nat : Z.to_nat grid_cols_pre = length (Znth i rows nil)).
      {
        apply Nat2Z.inj.
        rewrite <- Zlength_correct.
        rewrite Z2Nat.id by lia.
        rewrite PreH13.
        lia.
      }
      rewrite Hlen_nat.
      rewrite firstn_all.
      reflexivity.
    }
    assert (Hsumrow : sum = sum_z (Znth i rows nil)).
    { rewrite PreH17. exact Hrowfull. }
    assert (Htrip :
      row_trip_z (Znth i rows nil) capacity_pre =
      Z.quot (sum - 1) capacity_pre + 1).
    {
      unfold row_trip_z.
      rewrite <- Hsumrow.
      destruct (Z.eqb_spec sum 0); lia.
    }
    assert (Hstep :
      trips_prefix_z rows (i + 1) capacity_pre =
      trips_prefix_z rows i capacity_pre + row_trip_z (Znth i rows nil) capacity_pre).
    {
      unfold trips_prefix_z.
      set (n := Z.to_nat i).
      assert (Hnlt : (n < length rows)%nat).
      {
        subst n.
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
      }
      assert (Hincr : Z.to_nat (i + 1) = S n).
      { subst n. rewrite Z2Nat.inj_add by lia. simpl. lia. }
      pose proof (firstn_skipSn (@nil Z) n rows Hnlt) as Hsplit.
      rewrite Hincr.
      rewrite Hsplit at 1.
      replace (S n) with (length (firstn n rows) + 1)%nat.
      2:{ rewrite firstn_length_le by lia. lia. }
      rewrite firstn_app_2.
      simpl.
      rewrite map_app.
      simpl.
      rewrite fold_left_app.
      simpl.
      subst n.
      unfold Znth.
      reflexivity.
    }
    rewrite PreH14.
    rewrite <- Htrip.
    rewrite <- Hstep.
    reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_7_split_goal_1 : max_fill_entail_wit_7_split_goal_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_7 : max_fill_entail_wit_7.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_8_split_goal_1 : max_fill_entail_wit_8_split_goal_1.
Proof.
  pre_process_default; entailer!.
  assert (i = grid_rows_pre) by lia.
  subst i.
  exact PreH13.
Qed.

Lemma proof_of_max_fill_entail_wit_8_split_goal_2 : max_fill_entail_wit_8_split_goal_2.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try match goal with
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_8 : max_fill_entail_wit_8.
Proof.
  pre_process_default; entailer!.
  assert (i = grid_rows_pre) by lia.
  subst i.
  exact PreH13.
Qed.

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof.
  pre_process_default; entailer!.
  set (capn := Z.to_nat capacity_pre).
  assert (Hcapn_pos : (0 < capn)%nat).
  {
    apply Nat2Z.inj_lt.
    subst capn.
    rewrite Z2Nat.id by lia.
    lia.
  }
  assert (Hcap_eq : capacity_pre = Z.of_nat capn).
  {
    subst capn.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hfold_nat_add_acc :
    forall l acc,
      fold_left Nat.add l acc = (acc + fold_left Nat.add l 0)%nat).
  {
    intros l.
    induction l as [|a l IH]; intros acc; simpl.
    - lia.
    - rewrite (IH (acc + a)%nat).
      rewrite (IH a).
      lia.
  }
  assert (Hfold_z_add_acc :
    forall l acc,
      fold_left Z.add l acc = acc + fold_left Z.add l 0).
  {
    intros l.
    induction l as [|a l IH]; intros acc; simpl.
    - lia.
    - rewrite (IH (acc + a)).
      rewrite (IH a).
      lia.
  }
  assert (Hsum_nat :
    forall row len,
      Zlength row = len ->
      (forall c, 0 <= c < len -> 0 <= Znth c row 0 <= 1) ->
      sum_z row = Z.of_nat (fold_left Nat.add (map Z.to_nat row) 0%nat)).
  {
    induction row as [|x xs IH]; intros len Hlen Hcells.
    - reflexivity.
    - rewrite Zlength_cons in Hlen.
      assert (Hlen_eq : len = 1 + Zlength xs) by lia.
      assert (Hx : 0 <= x <= 1).
      {
        assert (H0 : 0 <= 0 < len).
        {
          pose proof (Zlength_nonneg xs) as Hxs_nonneg.
          split; [lia|].
          rewrite Hlen_eq.
          lia.
        }
        pose proof (Hcells 0 H0) as Hx.
        rewrite Znth0_cons in Hx.
        exact Hx.
      }
      assert (Hcells_tail : forall c, 0 <= c < Zlength xs -> 0 <= Znth c xs 0 <= 1).
      {
        intros c Hc.
        assert (Hc1_range : 0 <= c + 1 < len).
        {
          pose proof (Zlength_nonneg xs) as Hxs_nonneg.
          split.
          - lia.
          - rewrite Hlen_eq.
            lia.
        }
        pose proof (Hcells (c + 1) Hc1_range) as Hc1.
        rewrite Znth_cons in Hc1 by lia.
        replace (c + 1 - 1) with c in Hc1 by lia.
        exact Hc1.
      }
      assert (Hsumxs : sum_z xs = Z.of_nat (fold_left Nat.add (map Z.to_nat xs) 0%nat)).
      {
        apply IH with (len := len - 1).
        - lia.
        - intros c Hc. apply Hcells_tail. lia.
      }
      simpl.
      rewrite Hsumxs.
      rewrite (Hfold_nat_add_acc (map Z.to_nat xs) (Z.to_nat x)).
      rewrite Nat2Z.inj_add.
      assert (Hxnat : Z.of_nat (Z.to_nat x) = x).
      {
        rewrite Z2Nat.id by lia.
        reflexivity.
      }
      rewrite Hxnat.
      lia.
  }
  assert (Hrow_trip_eq :
    forall row,
      Zlength row = grid_cols_pre ->
      (forall c, 0 <= c < grid_cols_pre -> 0 <= Znth c row 0 <= 1) ->
      row_trip_z row capacity_pre =
      Z.of_nat ((count_water (nat_row_of_z row) + capn - 1) / capn)).
  {
    intros row Hlen Hcells.
    pose proof (Hsum_nat row grid_cols_pre Hlen Hcells) as Hsum.
    set (w := count_water (nat_row_of_z row)).
    assert (Hsumw : sum_z row = Z.of_nat w).
    {
      subst w.
      unfold count_water, nat_row_of_z.
      exact Hsum.
    }
    unfold row_trip_z.
    rewrite Hsumw.
    destruct (Z.eqb_spec (Z.of_nat w) 0) as [Hwzero|Hwpos].
    - assert (Hw : w = 0%nat) by lia.
      subst w.
      simpl.
      rewrite Nat.div_small by lia.
      reflexivity.
    - assert (0 < Z.of_nat w) by lia.
      rewrite Z.quot_div_nonneg by lia.
      rewrite Z.add_comm.
      rewrite <- Z.div_add_l by lia.
      replace (1 * capacity_pre + (Z.of_nat w - 1)) with (Z.of_nat w + capacity_pre - 1) by ring.
      rewrite Hcap_eq.
      replace (Z.of_nat w + Z.of_nat capn - 1) with (Z.of_nat (w + capn - 1)).
      2:{
        replace (Z.of_nat w + Z.of_nat capn) with (Z.of_nat (w + capn)).
        2:{
          rewrite Nat2Z.inj_add.
          reflexivity.
        }
        rewrite Nat2Z.inj_sub by lia.
        reflexivity.
      }
      rewrite <- Nat2Z.inj_div.
      reflexivity.
  }
  assert (Hreq_acc :
    forall (grid : list (list nat)) (acc : nat),
      fold_left
        (fun acc well =>
           (acc + (count_water well + capn - 1) / capn)%nat)
        grid acc =
      (acc + required_trips_impl grid capn)%nat).
  {
    intros grid.
    induction grid as [|well grid IH]; intros acc; simpl.
    - unfold required_trips_impl. simpl. lia.
    - set (t := ((count_water well + capn - 1) / capn)%nat).
      change ((acc + required_trips_impl (well :: grid) capn)%nat)
        with
          ((acc +
            fold_left
              (fun acc well =>
                 (acc + (count_water well + capn - 1) / capn)%nat)
              grid t)%nat).
      rewrite (IH (acc + t)%nat).
      rewrite (IH t).
      lia.
  }
  assert (Hlen_rows :
    forall r, 0 <= r < Zlength rows -> Zlength (Znth r rows nil) = grid_cols_pre).
  {
    intros r Hr.
    rewrite (Znth_indep rows r nil __default__List_Z) by exact Hr.
    apply PreH8.
    lia.
  }
  assert (Hcells_rows :
    forall r c,
      (((0 <= r /\ r < Zlength rows) /\ 0 <= c) /\ c < grid_cols_pre) ->
      0 <= Znth c (Znth r rows nil) 0 <= 1).
  {
    intros r c Hrc.
    destruct Hrc as [[[Hrlo Hrhi] Hclo] Hchi].
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH9.
    repeat split; lia.
  }
  assert (Htrips_rows :
    forall rs,
      (forall r, 0 <= r < Zlength rs -> Zlength (Znth r rs nil) = grid_cols_pre) ->
      (forall r c,
         (((0 <= r /\ r < Zlength rs) /\ 0 <= c) /\ c < grid_cols_pre) ->
         0 <= Znth c (Znth r rs nil) 0 <= 1) ->
      trips_prefix_z rs (Zlength rs) capacity_pre =
      Z.of_nat (required_trips_impl (nat_grid_of_z rs) capn)).
  {
    induction rs as [|row rs IH]; intros HlenRows HcellsRows.
    - reflexivity.
    - assert (Hlen0 : Zlength row = grid_cols_pre).
      {
        assert (H0_range : 0 <= 0 < Zlength (row :: rs)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          lia.
        }
        pose proof (HlenRows 0 H0_range) as H0.
        rewrite Znth0_cons in H0.
        exact H0.
      }
      assert (Hcells0 : forall c, 0 <= c < grid_cols_pre -> 0 <= Znth c row 0 <= 1).
      {
        intros c Hc.
        assert (H0_range : (((0 <= 0 /\ 0 < Zlength (row :: rs)) /\ 0 <= c) /\ c < grid_cols_pre)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          repeat split; lia.
        }
        pose proof (HcellsRows 0 c H0_range) as H0.
        rewrite Znth0_cons in H0.
        exact H0.
      }
      assert (HlenTail :
        forall r, 0 <= r < Zlength rs -> Zlength (Znth r rs nil) = grid_cols_pre).
      {
        intros r Hr.
        assert (Hr1_range : 0 <= r + 1 < Zlength (row :: rs)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          lia.
        }
        pose proof (HlenRows (r + 1) Hr1_range) as Hr1.
        rewrite Znth_cons in Hr1 by lia.
        replace (r + 1 - 1) with r in Hr1 by lia.
        exact Hr1.
      }
      assert (HcellsTail :
        forall r c,
          (((0 <= r /\ r < Zlength rs) /\ 0 <= c) /\ c < grid_cols_pre) ->
          0 <= Znth c (Znth r rs nil) 0 <= 1).
      {
        intros r c Hrc.
        assert (Hr1_range :
          (((0 <= r + 1 /\ r + 1 < Zlength (row :: rs)) /\ 0 <= c) /\ c < grid_cols_pre)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          destruct Hrc as [[[Hrlo Hrhi] Hclo] Hchi].
          repeat split; lia.
        }
        pose proof (HcellsRows (r + 1) c Hr1_range) as Hr1.
        rewrite Znth_cons in Hr1 by lia.
        replace (r + 1 - 1) with r in Hr1 by lia.
        exact Hr1.
      }
      unfold trips_prefix_z.
      rewrite firstn_all2.
      2:{
        rewrite Zlength_correct.
        lia.
      }
      simpl.
      rewrite Hfold_z_add_acc.
      unfold nat_grid_of_z at 1.
      simpl.
      change (required_trips_impl (nat_row_of_z row :: map nat_row_of_z rs) capn)
        with
          (fold_left
             (fun acc well =>
                (acc + (count_water well + capn - 1) / capn)%nat)
             (map nat_row_of_z rs)
             ((count_water (nat_row_of_z row) + capn - 1) / capn)%nat).
      rewrite (Hreq_acc (map nat_row_of_z rs)
        ((count_water (nat_row_of_z row) + capn - 1) / capn)%nat).
      rewrite Nat2Z.inj_add.
      rewrite (Hrow_trip_eq row Hlen0 Hcells0).
      change (required_trips_impl (map nat_row_of_z rs) capn)
        with (required_trips_impl (nat_grid_of_z rs) capn).
      assert (Htailprefix :
        trips_prefix_z rs (Zlength rs) capacity_pre =
        fold_left Z.add
          (map (fun row0 : list Z => row_trip_z row0 capacity_pre) rs) 0).
      {
        unfold trips_prefix_z.
        rewrite firstn_all2.
        2:{
          rewrite Zlength_correct.
          lia.
        }
        reflexivity.
      }
      rewrite <- Htailprefix.
      specialize (IH HlenTail HcellsTail).
      rewrite IH.
      reflexivity.
  }
  unfold problem_115_spec_z, problem_115_spec.
  rewrite PreH10.
  rewrite <- PreH7.
  rewrite (Htrips_rows rows Hlen_rows Hcells_rows).
  subst capn.
  rewrite Nat2Z.id.
  reflexivity.
Qed.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process_default; entailer!.
  set (capn := Z.to_nat capacity_pre).
  assert (Hcapn_pos : (0 < capn)%nat).
  {
    apply Nat2Z.inj_lt.
    subst capn.
    rewrite Z2Nat.id by lia.
    lia.
  }
  assert (Hcap_eq : capacity_pre = Z.of_nat capn).
  {
    subst capn.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hfold_nat_add_acc :
    forall l acc,
      fold_left Nat.add l acc = (acc + fold_left Nat.add l 0)%nat).
  {
    intros l.
    induction l as [|a l IH]; intros acc; simpl.
    - lia.
    - rewrite (IH (acc + a)%nat).
      rewrite (IH a).
      lia.
  }
  assert (Hfold_z_add_acc :
    forall l acc,
      fold_left Z.add l acc = acc + fold_left Z.add l 0).
  {
    intros l.
    induction l as [|a l IH]; intros acc; simpl.
    - lia.
    - rewrite (IH (acc + a)).
      rewrite (IH a).
      lia.
  }
  assert (Hsum_nat :
    forall row len,
      Zlength row = len ->
      (forall c, 0 <= c < len -> 0 <= Znth c row 0 <= 1) ->
      sum_z row = Z.of_nat (fold_left Nat.add (map Z.to_nat row) 0%nat)).
  {
    induction row as [|x xs IH]; intros len Hlen Hcells.
    - reflexivity.
    - rewrite Zlength_cons in Hlen.
      assert (Hlen_eq : len = 1 + Zlength xs) by lia.
      assert (Hx : 0 <= x <= 1).
      {
        assert (H0 : 0 <= 0 < len).
        {
          pose proof (Zlength_nonneg xs) as Hxs_nonneg.
          split; [lia|].
          rewrite Hlen_eq.
          lia.
        }
        pose proof (Hcells 0 H0) as Hx.
        rewrite Znth0_cons in Hx.
        exact Hx.
      }
      assert (Hcells_tail : forall c, 0 <= c < Zlength xs -> 0 <= Znth c xs 0 <= 1).
      {
        intros c Hc.
        assert (Hc1_range : 0 <= c + 1 < len).
        {
          pose proof (Zlength_nonneg xs) as Hxs_nonneg.
          split.
          - lia.
          - rewrite Hlen_eq.
            lia.
        }
        pose proof (Hcells (c + 1) Hc1_range) as Hc1.
        rewrite Znth_cons in Hc1 by lia.
        replace (c + 1 - 1) with c in Hc1 by lia.
        exact Hc1.
      }
      assert (Hsumxs : sum_z xs = Z.of_nat (fold_left Nat.add (map Z.to_nat xs) 0%nat)).
      {
        apply IH with (len := len - 1).
        - lia.
        - intros c Hc. apply Hcells_tail. lia.
      }
      simpl.
      rewrite Hsumxs.
      rewrite (Hfold_nat_add_acc (map Z.to_nat xs) (Z.to_nat x)).
      rewrite Nat2Z.inj_add.
      assert (Hxnat : Z.of_nat (Z.to_nat x) = x).
      {
        rewrite Z2Nat.id by lia.
        reflexivity.
      }
      rewrite Hxnat.
      lia.
  }
  assert (Hrow_trip_eq :
    forall row,
      Zlength row = grid_cols_pre ->
      (forall c, 0 <= c < grid_cols_pre -> 0 <= Znth c row 0 <= 1) ->
      row_trip_z row capacity_pre =
      Z.of_nat ((count_water (nat_row_of_z row) + capn - 1) / capn)).
  {
    intros row Hlen Hcells.
    pose proof (Hsum_nat row grid_cols_pre Hlen Hcells) as Hsum.
    set (w := count_water (nat_row_of_z row)).
    assert (Hsumw : sum_z row = Z.of_nat w).
    {
      subst w.
      unfold count_water, nat_row_of_z.
      exact Hsum.
    }
    unfold row_trip_z.
    rewrite Hsumw.
    destruct (Z.eqb_spec (Z.of_nat w) 0) as [Hwzero|Hwpos].
    - assert (Hw : w = 0%nat) by lia.
      subst w.
      simpl.
      rewrite Nat.div_small by lia.
      reflexivity.
    - assert (0 < Z.of_nat w) by lia.
      rewrite Z.quot_div_nonneg by lia.
      rewrite Z.add_comm.
      rewrite <- Z.div_add_l by lia.
      replace (1 * capacity_pre + (Z.of_nat w - 1)) with (Z.of_nat w + capacity_pre - 1) by ring.
      rewrite Hcap_eq.
      replace (Z.of_nat w + Z.of_nat capn - 1) with (Z.of_nat (w + capn - 1)).
      2:{
        replace (Z.of_nat w + Z.of_nat capn) with (Z.of_nat (w + capn)).
        2:{
          rewrite Nat2Z.inj_add.
          reflexivity.
        }
        rewrite Nat2Z.inj_sub by lia.
        reflexivity.
      }
      rewrite <- Nat2Z.inj_div.
      reflexivity.
  }
  assert (Hreq_acc :
    forall (grid : list (list nat)) (acc : nat),
      fold_left
        (fun acc well =>
           (acc + (count_water well + capn - 1) / capn)%nat)
        grid acc =
      (acc + required_trips_impl grid capn)%nat).
  {
    intros grid.
    induction grid as [|well grid IH]; intros acc; simpl.
    - unfold required_trips_impl. simpl. lia.
    - set (t := ((count_water well + capn - 1) / capn)%nat).
      change ((acc + required_trips_impl (well :: grid) capn)%nat)
        with
          ((acc +
            fold_left
              (fun acc well =>
                 (acc + (count_water well + capn - 1) / capn)%nat)
              grid t)%nat).
      rewrite (IH (acc + t)%nat).
      rewrite (IH t).
      lia.
  }
  assert (Hlen_rows :
    forall r, 0 <= r < Zlength rows -> Zlength (Znth r rows nil) = grid_cols_pre).
  {
    intros r Hr.
    rewrite (Znth_indep rows r nil __default__List_Z) by exact Hr.
    apply PreH8.
    lia.
  }
  assert (Hcells_rows :
    forall r c,
      (((0 <= r /\ r < Zlength rows) /\ 0 <= c) /\ c < grid_cols_pre) ->
      0 <= Znth c (Znth r rows nil) 0 <= 1).
  {
    intros r c Hrc.
    destruct Hrc as [[[Hrlo Hrhi] Hclo] Hchi].
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH9.
    repeat split; lia.
  }
  assert (Htrips_rows :
    forall rs,
      (forall r, 0 <= r < Zlength rs -> Zlength (Znth r rs nil) = grid_cols_pre) ->
      (forall r c,
         (((0 <= r /\ r < Zlength rs) /\ 0 <= c) /\ c < grid_cols_pre) ->
         0 <= Znth c (Znth r rs nil) 0 <= 1) ->
      trips_prefix_z rs (Zlength rs) capacity_pre =
      Z.of_nat (required_trips_impl (nat_grid_of_z rs) capn)).
  {
    induction rs as [|row rs IH]; intros HlenRows HcellsRows.
    - reflexivity.
    - assert (Hlen0 : Zlength row = grid_cols_pre).
      {
        assert (H0_range : 0 <= 0 < Zlength (row :: rs)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          lia.
        }
        pose proof (HlenRows 0 H0_range) as H0.
        rewrite Znth0_cons in H0.
        exact H0.
      }
      assert (Hcells0 : forall c, 0 <= c < grid_cols_pre -> 0 <= Znth c row 0 <= 1).
      {
        intros c Hc.
        assert (H0_range : (((0 <= 0 /\ 0 < Zlength (row :: rs)) /\ 0 <= c) /\ c < grid_cols_pre)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          repeat split; lia.
        }
        pose proof (HcellsRows 0 c H0_range) as H0.
        rewrite Znth0_cons in H0.
        exact H0.
      }
      assert (HlenTail :
        forall r, 0 <= r < Zlength rs -> Zlength (Znth r rs nil) = grid_cols_pre).
      {
        intros r Hr.
        assert (Hr1_range : 0 <= r + 1 < Zlength (row :: rs)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          lia.
        }
        pose proof (HlenRows (r + 1) Hr1_range) as Hr1.
        rewrite Znth_cons in Hr1 by lia.
        replace (r + 1 - 1) with r in Hr1 by lia.
        exact Hr1.
      }
      assert (HcellsTail :
        forall r c,
          (((0 <= r /\ r < Zlength rs) /\ 0 <= c) /\ c < grid_cols_pre) ->
          0 <= Znth c (Znth r rs nil) 0 <= 1).
      {
        intros r c Hrc.
        assert (Hr1_range :
          (((0 <= r + 1 /\ r + 1 < Zlength (row :: rs)) /\ 0 <= c) /\ c < grid_cols_pre)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg rs) as Hrs_nonneg.
          destruct Hrc as [[[Hrlo Hrhi] Hclo] Hchi].
          repeat split; lia.
        }
        pose proof (HcellsRows (r + 1) c Hr1_range) as Hr1.
        rewrite Znth_cons in Hr1 by lia.
        replace (r + 1 - 1) with r in Hr1 by lia.
        exact Hr1.
      }
      unfold trips_prefix_z.
      rewrite firstn_all2.
      2:{
        rewrite Zlength_correct.
        lia.
      }
      simpl.
      rewrite Hfold_z_add_acc.
      unfold nat_grid_of_z at 1.
      simpl.
      change (required_trips_impl (nat_row_of_z row :: map nat_row_of_z rs) capn)
        with
          (fold_left
             (fun acc well =>
                (acc + (count_water well + capn - 1) / capn)%nat)
             (map nat_row_of_z rs)
             ((count_water (nat_row_of_z row) + capn - 1) / capn)%nat).
      rewrite (Hreq_acc (map nat_row_of_z rs)
        ((count_water (nat_row_of_z row) + capn - 1) / capn)%nat).
      rewrite Nat2Z.inj_add.
      rewrite (Hrow_trip_eq row Hlen0 Hcells0).
      change (required_trips_impl (map nat_row_of_z rs) capn)
        with (required_trips_impl (nat_grid_of_z rs) capn).
      assert (Htailprefix :
        trips_prefix_z rs (Zlength rs) capacity_pre =
        fold_left Z.add
          (map (fun row0 : list Z => row_trip_z row0 capacity_pre) rs) 0).
      {
        unfold trips_prefix_z.
        rewrite firstn_all2.
        2:{
          rewrite Zlength_correct.
          lia.
        }
        reflexivity.
      }
      rewrite <- Htailprefix.
      specialize (IH HlenTail HcellsTail).
      rewrite IH.
      reflexivity.
  }
  unfold problem_115_spec_z, problem_115_spec.
  rewrite PreH10.
  rewrite <- PreH7.
  rewrite (Htrips_rows rows Hlen_rows Hcells_rows).
  subst capn.
  rewrite Nat2Z.id.
  reflexivity.
Qed.
