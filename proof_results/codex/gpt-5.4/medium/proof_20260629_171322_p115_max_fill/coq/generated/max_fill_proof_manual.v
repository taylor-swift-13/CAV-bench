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
From SimpleC.EE.CAV.proof_20260629_171322_p115_max_fill Require Import max_fill_goal.
From SimpleC.EE.CAV.proof_20260629_171322_p115_max_fill Require Import max_fill_proof_auto.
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
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH15 i j ltac:(repeat split; lia)).
  entailer!.
Qed.

Lemma proof_of_max_fill_safety_wit_6_split_goal_2 : max_fill_safety_wit_6_split_goal_2.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH15 i j ltac:(repeat split; lia)).
  entailer!.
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
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_1 : max_fill_safety_wit_8_split_goal_1.
Proof.
  pre_process_default.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  entailer!.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_2 : max_fill_safety_wit_8_split_goal_2.
Proof.
  pre_process_default.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  entailer!.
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
  pre_process_default.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  entailer!.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_2 : max_fill_safety_wit_9_split_goal_2.
Proof.
  pre_process_default.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  entailer!.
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

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_2 : max_fill_entail_wit_2_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  apply PreH12; lia.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_3 : max_fill_entail_wit_2_split_goal_3.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_spatial : max_fill_entail_wit_2_split_goal_spatial.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  cancel.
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
      (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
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
  pre_process_default.
  entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH15 i j ltac:(repeat split; lia)).
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_2 : max_fill_entail_wit_4_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH15 i j ltac:(repeat split; lia)).
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_3 : max_fill_entail_wit_4_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  assert (Hprefix_step :
    forall row k,
      0 <= k < Zlength row ->
      row_sum_prefix_z row (k + 1) = row_sum_prefix_z row k + Znth k row 0).
  {
    intros row k Hk.
    unfold row_sum_prefix_z, Znth.
    rewrite Zlength_correct in Hk.
    assert (Hk_nat : (Z.to_nat k < length row)%nat) by lia.
    replace (Z.to_nat (k + 1)) with (Z.to_nat k + 1)%nat by lia.
    pose proof (sublist_one_ele' 0 (Z.to_nat k) row (conj (Nat.le_0_l _) Hk_nat)) as Hsnoc.
    unfold Nsublist in Hsnoc.
    simpl in Hsnoc.
    rewrite Hsnoc.
    assert (Hsum_app_single : forall l z, sum_z (l ++ z :: nil) = sum_z l + z).
    {
      intros l z.
      induction l as [|a l IH]; simpl; lia.
    }
    apply Hsum_app_single.
  }
  rewrite PreH20.
  rewrite (Znth_indep rows i __default__List_Z nil) by lia.
  symmetry.
  apply Hprefix_step.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  right.
  pre_process_default.
  entailer!.
  - assert (Hprefix_step :
      forall row k,
        0 <= k < Zlength row ->
        row_sum_prefix_z row (k + 1) = row_sum_prefix_z row k + Znth k row 0).
    {
      intros row k Hk.
      unfold row_sum_prefix_z, Znth.
      rewrite Zlength_correct in Hk.
      assert (Hk_nat : (Z.to_nat k < length row)%nat) by lia.
      replace (Z.to_nat (k + 1)) with (Z.to_nat k + 1)%nat by lia.
      pose proof (sublist_one_ele' 0 (Z.to_nat k) row (conj (Nat.le_0_l _) Hk_nat)) as Hsnoc.
      unfold Nsublist in Hsnoc.
      simpl in Hsnoc.
      rewrite Hsnoc.
      assert (Hsum_app_single : forall l z, sum_z (l ++ z :: nil) = sum_z l + z).
      {
        intros l z.
        induction l as [|a l IH]; simpl; lia.
      }
      apply Hsum_app_single.
    }
    rewrite PreH20.
    symmetry.
    apply Hprefix_step.
    lia.
  - pose proof (PreH15 i j ltac:(repeat split; lia)) as Hcell.
    rewrite (Znth_indep rows i __default__List_Z nil) in Hcell by lia.
    lia.
  - pose proof (PreH15 i j ltac:(repeat split; lia)) as Hcell.
    rewrite (Znth_indep rows i __default__List_Z nil) in Hcell by lia.
    lia.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_1 : max_fill_entail_wit_5_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  assert (j = grid_cols_pre) by lia.
  subst j.
  replace (Znth i rows __default__List_Z) with (Znth i rows nil) by
    (apply Znth_indep; lia).
  exact PreH20.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_2 : max_fill_entail_wit_5_split_goal_2.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_spatial : max_fill_entail_wit_5_split_goal_spatial.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i grid_rows_pre row_ptr rows
    (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i grid_rows_pre row_ptr rows
    (Znth i rows __default__List_Z)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows __default__List_Z))
    (Znth i rows __default__List_Z)) with
    (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
      (Znth i rows __default__List_Z)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  assert (j = grid_cols_pre) by lia.
  subst j.
  replace (Znth i rows __default__List_Z) with (Znth i rows nil) by
    (apply Znth_indep; lia).
  exact PreH20.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof.
  pre_process_default.
  assert (Hrowlen : Zlength (Znth i rows nil) = grid_cols_pre).
  {
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    apply PreH12; lia.
  }
  assert (Hfirstn_snoc :
    firstn (Z.to_nat (i + 1)) rows =
    firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
  {
    rewrite Zlength_correct in PreH10.
    assert (Hi_nat : (Z.to_nat i < length rows)%nat) by lia.
    replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat by lia.
    pose proof (@sublist_one_ele' (list Z) nil (Z.to_nat i) rows
      (conj (Nat.le_0_l _) Hi_nat)) as Hsnoc.
    unfold Nsublist in Hsnoc.
    simpl in Hsnoc.
    exact Hsnoc.
  }
  assert (Hrow_sum :
    row_sum_prefix_z (Znth i rows nil) grid_cols_pre = sum_z (Znth i rows nil)).
  {
    assert (Hlen_z : Z.of_nat (length (Znth i rows nil)) = grid_cols_pre).
    {
      rewrite <- Zlength_correct.
      exact Hrowlen.
    }
    assert (Hlen_nat : length (Znth i rows nil) = Z.to_nat grid_cols_pre) by lia.
    unfold row_sum_prefix_z.
    rewrite <- Hlen_nat.
    rewrite firstn_all.
    reflexivity.
  }
  assert (Htrip_current :
    row_trip_z (Znth i rows nil) capacity_pre = Z.quot (sum - 1) capacity_pre + 1).
  {
    unfold row_trip_z.
    rewrite <- Hrow_sum.
    rewrite <- PreH17.
    destruct (Z.eqb sum 0) eqn:Hsum_zero.
    - apply Z.eqb_eq in Hsum_zero.
      lia.
    - reflexivity.
  }
  entailer!.
  unfold trips_prefix_z.
  rewrite Hfirstn_snoc.
  rewrite map_app.
  rewrite fold_left_app.
  simpl.
  rewrite PreH16.
  rewrite Htrip_current.
  reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof.
  pre_process_default.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_3 : max_fill_entail_wit_6_1_split_goal_3.
Proof.
  pre_process_default.
  assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
    (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_4 : max_fill_entail_wit_6_1_split_goal_4.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  - assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
      (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
    lia.
  - assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1) by
      (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]).
    nia.
  - assert (Hrowlen : Zlength (Znth i rows nil) = grid_cols_pre).
    {
      rewrite (Znth_indep rows i nil __default__List_Z) by lia.
      apply PreH12; lia.
    }
    assert (Hfirstn_snoc :
      firstn (Z.to_nat (i + 1)) rows =
      firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
    {
      rewrite Zlength_correct in PreH10.
      assert (Hi_nat : (Z.to_nat i < length rows)%nat) by lia.
      replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat by lia.
      pose proof (@sublist_one_ele' (list Z) nil (Z.to_nat i) rows
        (conj (Nat.le_0_l _) Hi_nat)) as Hsnoc.
      unfold Nsublist in Hsnoc.
      simpl in Hsnoc.
      exact Hsnoc.
    }
    assert (Hrow_sum :
      row_sum_prefix_z (Znth i rows nil) grid_cols_pre = sum_z (Znth i rows nil)).
    {
      assert (Hlen_z : Z.of_nat (length (Znth i rows nil)) = grid_cols_pre).
      {
        rewrite <- Zlength_correct.
        exact Hrowlen.
      }
      assert (Hlen_nat : length (Znth i rows nil) = Z.to_nat grid_cols_pre) by lia.
      unfold row_sum_prefix_z.
      rewrite <- Hlen_nat.
      rewrite firstn_all.
      reflexivity.
    }
    assert (Htrip_current :
      row_trip_z (Znth i rows nil) capacity_pre = Z.quot (sum - 1) capacity_pre + 1).
    {
      unfold row_trip_z.
      rewrite <- Hrow_sum.
      rewrite <- PreH17.
      destruct (Z.eqb sum 0) eqn:Hsum_zero.
      + apply Z.eqb_eq in Hsum_zero.
        lia.
      + reflexivity.
    }
    unfold trips_prefix_z.
    rewrite Hfirstn_snoc.
    rewrite map_app.
    rewrite fold_left_app.
    simpl.
    rewrite PreH16.
    rewrite Htrip_current.
    reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  assert (sum = 0) by lia.
  subst sum.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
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

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof.
  pre_process_default.
  assert (Hi : i = grid_rows_pre) by lia.
  subst i.
  unfold problem_115_spec_z, problem_115_spec.
  assert (Hcount_right : forall well, count_water well = fold_right Nat.add 0 well).
  {
    intro well.
    unfold count_water.
    rewrite fold_symmetric.
    - reflexivity.
    - intros; lia.
    - intro; lia.
  }
  assert (Hsum_count :
    forall row,
      (forall j, 0 <= j < Zlength row -> 0 <= Znth j row 0 <= 1) ->
      sum_z row = Z.of_nat (count_water (nat_row_of_z row))).
  {
    intros row.
    induction row as [|x xs IH]; intros Hrow; simpl.
    - reflexivity.
    - assert (Hx : 0 <= x <= 1).
      { specialize (Hrow 0). simpl in Hrow. apply Hrow. lia. }
      assert (Hxs : forall j, 0 <= j < Zlength xs -> 0 <= Znth j xs 0 <= 1).
      {
        intros j Hj.
        specialize (Hrow (j + 1)).
        simpl in Hrow.
        replace (Znth (j + 1) (x :: xs) 0) with (Znth j xs 0) in Hrow by reflexivity.
        apply Hrow. lia.
      }
      specialize (IH Hxs).
      rewrite Hcount_right in IH.
      rewrite Hcount_right.
      destruct Hx as [Hx0 Hx1].
      assert (Hx01 : x = 0 \/ x = 1) by lia.
      destruct Hx01 as [-> | ->]; simpl; rewrite IH; reflexivity.
  }
  assert (Hrow_trip_nat :
    forall row,
      (forall j, 0 <= j < Zlength row -> 0 <= Znth j row 0 <= 1) ->
      row_trip_z row capacity_pre =
      Z.of_nat ((count_water (nat_row_of_z row) + Z.to_nat capacity_pre - 1) / Z.to_nat capacity_pre)).
  {
    intros row Hrow.
    pose proof (Hsum_count row Hrow) as Hsum.
    unfold row_trip_z.
    destruct (Z.eqb_spec (sum_z row) 0) as [Hzero | Hnonzero].
    - assert (Hcount0 : count_water (nat_row_of_z row) = 0).
      {
        apply Nat2Z.inj.
        rewrite <- Hsum.
        lia.
      }
      rewrite Hzero, Hcount0.
      assert (Hcapnat : 0 < Z.to_nat capacity_pre)%nat by lia.
      apply Z.of_nat_eq_0.
      apply Nat.div_small.
      lia.
    - rewrite Z.quot_div_nonneg by lia.
      assert (Hcapnat : 0 < Z.to_nat capacity_pre)%nat by lia.
      rewrite Nat2Z.inj_div by lia.
      rewrite Nat2Z.inj_sub by lia.
      rewrite Nat2Z.inj_add.
      rewrite Z2Nat.id by lia.
      rewrite Z2Nat.id by lia.
      rewrite <- Hsum.
      replace (sum_z row + capacity_pre - 1)%Z with ((sum_z row - 1) + capacity_pre)%Z by lia.
      rewrite Z.div_add by lia.
      lia.
  }
  assert (Hfold :
    forall rs zacc nacc,
      zacc = Z.of_nat nacc ->
      (forall r c,
        0 <= r < Zlength rs ->
        0 <= c < Zlength (Znth r rs nil) ->
        0 <= Znth c (Znth r rs nil) 0 <= 1) ->
      fold_left Z.add (map (fun row => row_trip_z row capacity_pre) rs) zacc =
      Z.of_nat
        (fold_left
          (fun acc well =>
             let w := count_water well in
             acc + (w + Z.to_nat capacity_pre - 1) / Z.to_nat capacity_pre)
          (nat_grid_of_z rs) nacc)).
  {
    intros rs.
    induction rs as [|row rs IH]; intros zacc nacc Hzacc Hcells; simpl.
    - exact Hzacc.
    - assert (Hrow :
        forall j, 0 <= j < Zlength row -> 0 <= Znth j row 0 <= 1).
      {
        intros j Hj.
        specialize (Hcells 0 j).
        simpl in Hcells.
        replace (Znth 0 (row :: rs) nil) with row in Hcells by reflexivity.
        apply Hcells; lia.
      }
      assert (Htail :
        forall r c,
          0 <= r < Zlength rs ->
          0 <= c < Zlength (Znth r rs nil) ->
          0 <= Znth c (Znth r rs nil) 0 <= 1).
      {
        intros r c Hr Hc.
        specialize (Hcells (r + 1) c).
        simpl in Hcells.
        replace (Znth (r + 1) (row :: rs) nil) with (Znth r rs nil) in Hcells by reflexivity.
        apply Hcells; lia.
      }
      rewrite (Hrow_trip_nat row Hrow).
      eapply IH.
      2: exact Htail.
      rewrite Hzacc, Nat2Z.inj_add.
      reflexivity.
  }
  assert (Hcells :
    forall r c,
      0 <= r < Zlength rows ->
      0 <= c < Zlength (Znth r rows nil) ->
      0 <= Znth c (Znth r rows nil) 0 <= 1).
  {
    intros r c Hr Hc.
    rewrite (Znth_indep rows r nil __default__List_Z) by lia.
    apply PreH13.
    split; [lia |].
    rewrite (PreH12 r) in Hc by lia.
    lia.
  }
  replace (trips_prefix_z rows grid_rows_pre capacity_pre) with
    (trips_prefix_z rows (Zlength rows) capacity_pre) in PreH16 by lia.
  unfold trips_prefix_z in PreH16.
  rewrite Zlength_correct in PreH16.
  rewrite Z2Nat.id in PreH16 by lia.
  rewrite firstn_all in PreH16.
  pose proof (Hfold rows 0%Z 0%nat eq_refl Hcells) as Hspec.
  rewrite Hspec in PreH16.
  rewrite PreH16.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process_default.
  entailer!.
  apply proof_of_max_fill_return_wit_1_split_goal_1; auto.
Qed.
