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
From SimpleC.EE.CAV.verify_20260628_13293119025_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260628_13293119025_p115_max_fill Require Import p115_max_fill_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p115_max_fill.
Local Open Scope sac.

Lemma proof_of_max_fill_safety_wit_6_split_goal_1 : max_fill_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_6_split_goal_2 : max_fill_safety_wit_6_split_goal_2.
Proof. Abort.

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
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_8_split_goal_2 : max_fill_safety_wit_8_split_goal_2.
Proof. Abort.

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
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_9_split_goal_2 : max_fill_safety_wit_9_split_goal_2.
Proof. Abort.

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
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_1_split_goal_2 : max_fill_entail_wit_1_split_goal_2.
Proof. Abort.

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
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2_split_goal_2 : max_fill_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2_split_goal_3 : max_fill_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2_split_goal_spatial : max_fill_entail_wit_2_split_goal_spatial.
Proof. Abort.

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
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_3_split_goal_2 : max_fill_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!.
  unfold row_sum_prefix_z in PreH19.
  simpl in PreH19.
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_1 : max_fill_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4_split_goal_2 : max_fill_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4_split_goal_3 : max_fill_entail_wit_4_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  pre_process_default.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH18 i j ltac:(repeat split; lia)).
  assert (Hsum_app : forall l x, sum_z (l ++ x :: nil) = sum_z l + x).
  { induction l; intros; simpl; [lia | rewrite IHl; lia]. }
  Exists row_ptr_2.
  entailer!.
  unfold row_sum_prefix_z in *.
  rewrite PreH20.
  rewrite <- Hsum_app.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
  assert (Hsplit :
    firstn (S (Z.to_nat j)) (Znth i rows __default__List_Z) =
    firstn (Z.to_nat j) (Znth i rows __default__List_Z) ++
    Znth j (Znth i rows __default__List_Z) 0 :: nil).
  {
    assert (Hlen_row' :
      length (Znth i rows __default__List_Z) = Z.to_nat grid_cols_pre).
    {
      rewrite (Znth_indep rows i __default__List_Z nil) by lia.
      rewrite Zlength_correct in PreH19.
      lia.
    }
    rewrite (firstn_skipSn 0 (Z.to_nat j)
      (Znth i rows __default__List_Z)) at 1.
    2:{
      rewrite Hlen_row'.
      lia.
    }
    assert (Hlen_prefix :
      length (firstn (Z.to_nat j) (Znth i rows __default__List_Z)) = Z.to_nat j).
    {
      rewrite firstn_length_le.
      - lia.
      - rewrite Hlen_row'.
        lia.
    }
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hlen_prefix; lia).
    replace
      (S (Z.to_nat j) - length (firstn (Z.to_nat j) (Znth i rows __default__List_Z)))%nat
      with 1%nat
      by (rewrite Hlen_prefix; lia).
    simpl.
    reflexivity.
  }
  rewrite Hsplit.
  rewrite (Znth_indep rows i __default__List_Z nil) by lia.
  reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_1 : max_fill_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_5_split_goal_2 : max_fill_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_5_split_goal_spatial : max_fill_entail_wit_5_split_goal_spatial.
Proof. Abort.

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
  assert (Hj_eq : j = grid_cols_pre) by lia.
  subst j.
  unfold row_sum_prefix_z in *.
  assert (Hlen_row : length (Znth i rows __default__List_Z) = Z.to_nat grid_cols_pre).
  {
    rewrite (Znth_indep rows i __default__List_Z nil) by lia.
    rewrite Zlength_correct in PreH19.
    lia.
  }
  assert (Hlen_row_nil : length (Znth i rows nil) = Z.to_nat grid_cols_pre).
  {
    rewrite Zlength_correct in PreH19.
    lia.
  }
  assert (Hsum_full : sum = sum_z (Znth i rows nil)).
  {
    rewrite PreH20.
    rewrite firstn_all2 by (rewrite Hlen_row_nil; lia).
    reflexivity.
  }
  rewrite firstn_all2 by (rewrite Hlen_row; lia).
  rewrite (Znth_indep rows i __default__List_Z nil) by lia.
  rewrite <- Hsum_full.
  reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_3 : max_fill_entail_wit_6_1_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_4 : max_fill_entail_wit_6_1_split_goal_4.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  pre_process_default; try entailer!.
  - assert (Hquot_hi : Z.quot (sum - 1) capacity_pre <= sum - 1).
    {
      apply Z.quot_le_upper_bound; nia.
    }
    assert (Htrip_le : ((sum - 1) ÷ capacity_pre + 1) <= grid_cols_pre) by lia.
    nia.
  - assert (Hquot_lo : 0 <= Z.quot (sum - 1) capacity_pre).
    {
      apply Z.quot_pos; lia.
    }
    assert (Htrip_nonneg : 0 <= ((sum - 1) ÷ capacity_pre + 1)).
    {
      pose proof Hquot_lo.
      lia.
    }
    lia.
  - rewrite PreH10.
    unfold trips_prefix_z at 1 2.
    assert (Hlen_rows : length rows = Z.to_nat grid_rows_pre).
    {
      rewrite Zlength_correct in PreH16.
      lia.
    }
    assert (Hsplit_rows :
      firstn (Z.to_nat (i + 1)) rows =
      firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
    {
      rewrite (firstn_skipSn nil (Z.to_nat i) rows) at 1.
      2:{
        rewrite Hlen_rows.
        lia.
      }
      assert (Hlen_prefix :
        length (firstn (Z.to_nat i) rows) = Z.to_nat i).
      {
        rewrite firstn_length_le.
        - lia.
        - rewrite Hlen_rows.
          lia.
      }
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite firstn_app.
      assert (Hprefix_all :
        firstn (S (Z.to_nat i)) (firstn (Z.to_nat i) rows) =
        firstn (Z.to_nat i) rows).
      {
        apply firstn_all2.
        rewrite Hlen_prefix.
        lia.
      }
      rewrite Hprefix_all.
      replace
        (S (Z.to_nat i) - length (firstn (Z.to_nat i) rows))%nat
        with 1%nat by (rewrite Hlen_prefix; lia).
      simpl.
      change (nth (Z.to_nat i) rows nil) with (Znth i rows nil).
      reflexivity.
    }
    assert (Hsum_full : sum = sum_z (Znth i rows nil)).
    {
      pose proof (PreH18 i ltac:(split; lia)) as Hrowlen.
      rewrite (Znth_indep rows i __default__List_Z nil) in Hrowlen by lia.
      unfold row_sum_prefix_z in PreH13.
      rewrite Zlength_correct in Hrowlen.
      rewrite firstn_all2 in PreH13 by lia.
      exact PreH13.
    }
    rewrite Hsplit_rows.
    rewrite map_app.
    simpl.
    rewrite fold_left_app.
    simpl.
    unfold row_trip_z.
    rewrite <- Hsum_full.
    assert (Hsum_nz : (sum =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      lia.
    }
    rewrite Hsum_nz.
    reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process_default; try entailer!.
  assert (Hsum_zero : sum = 0).
  {
    lia.
  }
  rewrite PreH10.
  unfold trips_prefix_z at 1 2.
  assert (Hlen_rows : length rows = Z.to_nat grid_rows_pre).
  {
    rewrite Zlength_correct in PreH16.
    lia.
  }
  assert (Hsplit_rows :
    firstn (Z.to_nat (i + 1)) rows =
    firstn (Z.to_nat i) rows ++ Znth i rows nil :: nil).
  {
    rewrite (firstn_skipSn nil (Z.to_nat i) rows) at 1.
    2:{
      rewrite Hlen_rows.
      lia.
    }
    assert (Hlen_prefix :
      length (firstn (Z.to_nat i) rows) = Z.to_nat i).
    {
      rewrite firstn_length_le.
      - lia.
      - rewrite Hlen_rows.
        lia.
    }
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite firstn_app.
    assert (Hprefix_all :
      firstn (S (Z.to_nat i)) (firstn (Z.to_nat i) rows) =
      firstn (Z.to_nat i) rows).
    {
      apply firstn_all2.
      rewrite Hlen_prefix.
      lia.
    }
    rewrite Hprefix_all.
    replace
      (S (Z.to_nat i) - length (firstn (Z.to_nat i) rows))%nat
      with 1%nat by (rewrite Hlen_prefix; lia).
    simpl.
    change (nth (Z.to_nat i) rows nil) with (Znth i rows nil).
    reflexivity.
  }
  assert (Hsum_full : sum = sum_z (Znth i rows nil)).
  {
    pose proof (PreH18 i ltac:(split; lia)) as Hrowlen.
    rewrite (Znth_indep rows i __default__List_Z nil) in Hrowlen by lia.
    unfold row_sum_prefix_z in PreH13.
    rewrite Zlength_correct in Hrowlen.
    rewrite firstn_all2 in PreH13 by lia.
    exact PreH13.
  }
  rewrite Hsplit_rows.
  rewrite map_app.
  simpl.
  rewrite fold_left_app.
  simpl.
  unfold row_trip_z.
  rewrite <- Hsum_full.
  rewrite Hsum_zero.
  simpl.
  lia.
Qed.

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process_default.
  entailer!.
  assert (Hi : i = grid_rows_pre) by lia.
  subst i.
  unfold problem_115_spec_z, problem_115_spec.
  rewrite PreH14.
  assert (Hlen_rows : length rows = Z.to_nat grid_rows_pre).
  {
    rewrite Zlength_correct in PreH10.
    lia.
  }
  assert (Hcount_water_acc :
    forall row acc,
      Forall (fun x => 0 <= x) row ->
      fold_left Nat.add (nat_row_of_z row) acc = (acc + Z.to_nat (sum_z row))%nat).
  {
    intros row.
    induction row as [|a row IH]; intros acc Hfor; simpl.
    - lia.
    - inversion Hfor; subst.
      rewrite IH by assumption.
      replace (Z.to_nat (a + sum_z row)) with
        (Z.to_nat a + Z.to_nat (sum_z row))%nat.
      2:{
        assert (Hsum_nonneg_row : 0 <= sum_z row).
        {
          clear IH acc Hfor H1.
          induction H2; simpl; lia.
        }
        symmetry.
        apply Z2Nat.inj_add; lia.
      }
      lia.
  }
  assert (Hrow_nonneg_forall :
    forall k,
      (k < length rows)%nat ->
      Forall (fun x => 0 <= x) (nth k rows nil)).
  {
    intros k Hk.
    apply Forall_forall.
    intros x HIn.
    apply In_nth_error in HIn.
    destruct HIn as [j Hj].
    assert (Hlen_row : length (nth k rows nil) = Z.to_nat grid_cols_pre).
    {
      pose proof (PreH12 (Z.of_nat k)
        ltac:(rewrite <- PreH10; rewrite Zlength_correct; lia)) as Hlenz.
      rewrite (Znth_indep rows (Z.of_nat k) __default__List_Z nil) in Hlenz
        by (rewrite Zlength_correct; lia).
      rewrite Zlength_correct in Hlenz.
      unfold Znth in Hlenz.
      rewrite Nat2Z.id in Hlenz.
      apply Nat2Z.inj.
      rewrite Z2Nat.id by lia.
      exact Hlenz.
    }
    assert (Hjlt : (j < length (nth k rows nil))%nat).
    {
      apply nth_error_Some.
      rewrite Hj.
      discriminate.
    }
    assert (Hx : x = Znth (Z.of_nat j) (nth k rows nil) 0).
    {
      rewrite (@nth_error_nth' Z (nth k rows nil) j 0) in Hj by exact Hjlt.
      inversion Hj; subst.
      unfold Znth.
      rewrite Nat2Z.id.
      reflexivity.
    }
    subst x.
    assert (Hrk : 0 <= Z.of_nat k < grid_rows_pre).
    {
      rewrite <- PreH10.
      rewrite Zlength_correct.
      lia.
    }
    assert (Hcj : 0 <= Z.of_nat j < grid_cols_pre).
    {
      assert (Hlen_row_z : Z.of_nat (length (nth k rows nil)) = grid_cols_pre).
      {
        rewrite Hlen_row.
        apply Z2Nat.id.
        lia.
      }
      rewrite <- Hlen_row_z.
      lia.
    }
    pose proof (PreH13 (Z.of_nat k) (Z.of_nat j)
      ltac:(repeat split; lia)) as Hcell.
    destruct Hcell as [Hcell_nonneg _].
    rewrite (Znth_indep rows (Z.of_nat k) __default__List_Z nil) in Hcell_nonneg
      by (rewrite Zlength_correct; lia).
    unfold Znth in Hcell_nonneg.
    rewrite Nat2Z.id in Hcell_nonneg.
    rewrite Nat2Z.id in Hcell_nonneg.
    unfold Znth.
    rewrite Nat2Z.id.
    exact Hcell_nonneg.
  }
  assert (Hrow_trip_nat :
    forall k,
      (k < length rows)%nat ->
      row_trip_z (nth k rows nil) capacity_pre =
      Z.of_nat
        (((count_water (nat_row_of_z (nth k rows nil)) + Z.to_nat capacity_pre - 1)%nat) /
         Z.to_nat capacity_pre)).
  {
    intros k Hk.
    pose proof (Hrow_nonneg_forall k Hk) as Hfor.
    pose proof (Hcount_water_acc (nth k rows nil) 0%nat Hfor) as Hcount.
    simpl in Hcount.
    assert (Hsum_nonneg : 0 <= sum_z (nth k rows nil)).
    {
      clear Hcount.
      induction Hfor; simpl; lia.
    }
    unfold row_trip_z.
    destruct (Z.eq_dec (sum_z (nth k rows nil)) 0) as [Hzero|Hnz].
    - rewrite Hzero.
      simpl.
      unfold count_water.
      rewrite Hcount, Hzero.
      rewrite Nat.div_small; lia.
    - assert (Hneq : (sum_z (nth k rows nil) =? 0)%Z = false).
      {
        apply Z.eqb_neq.
        exact Hnz.
      }
      rewrite Hneq.
      unfold count_water.
      rewrite Hcount.
      rewrite Nat2Z.inj_div.
      rewrite Nat2Z.inj_sub by lia.
      rewrite Nat2Z.inj_add.
      rewrite Z2Nat.id by lia.
      rewrite Z2Nat.id by lia.
      change (Z.of_nat 1) with 1.
      rewrite Z.quot_div_nonneg by lia.
      replace (sum_z (nth k rows nil) + capacity_pre - 1)
        with ((sum_z (nth k rows nil) - 1) + 1 * capacity_pre) by lia.
      replace
        (((sum_z (nth k rows nil) - 1) + 1 * capacity_pre) / capacity_pre)
        with (((sum_z (nth k rows nil) - 1) / capacity_pre) + 1).
      2:{
        symmetry.
        apply Z.div_add.
        lia.
      }
      reflexivity.
  }
  assert (Hprefix_spec :
    forall k,
      (k <= length rows)%nat ->
      fold_left Z.add
        (map (fun row => row_trip_z row capacity_pre) (firstn k rows))
        0 =
      Z.of_nat
        (required_trips_impl
          (map nat_row_of_z (firstn k rows))
          (Z.to_nat capacity_pre))).
  {
    induction k as [|k IH]; intros Hk.
    - reflexivity.
    - assert (Hklt : (k < length rows)%nat) by lia.
      assert (Hsplit_rows :
        firstn (S k) rows =
        firstn k rows ++ nth k rows nil :: nil).
      {
        rewrite (firstn_skipSn nil k rows) at 1 by exact Hklt.
        assert (Hlen_prefix :
          length (firstn k rows) = k).
        {
          rewrite firstn_length_le; lia.
        }
        rewrite firstn_app.
        assert (Hprefix_all :
          firstn (S k) (firstn k rows) = firstn k rows).
        {
          apply firstn_all2.
          rewrite Hlen_prefix.
          lia.
        }
        rewrite Hprefix_all.
        replace (S k - length (firstn k rows))%nat
          with 1%nat by (rewrite Hlen_prefix; lia).
        simpl.
        reflexivity.
      }
      rewrite Hsplit_rows.
      rewrite map_app.
      simpl.
      rewrite fold_left_app.
      simpl.
      rewrite IH by lia.
      replace (map nat_row_of_z (firstn (S k) rows))
        with (map nat_row_of_z (firstn k rows ++ nth k rows nil :: nil)).
      2:{
        rewrite Hsplit_rows.
        reflexivity.
      }
      assert (Hreq_split :
        required_trips_impl
          (map nat_row_of_z (firstn k rows ++ nth k rows nil :: nil))
          (Z.to_nat capacity_pre) =
        (required_trips_impl
          (map nat_row_of_z (firstn k rows))
          (Z.to_nat capacity_pre) +
        required_trips_impl
          (nat_row_of_z (nth k rows nil) :: nil)
          (Z.to_nat capacity_pre))%nat).
      {
        unfold required_trips_impl.
        rewrite map_app.
        simpl.
        rewrite fold_left_app.
        simpl.
        reflexivity.
      }
      rewrite Hreq_split.
      rewrite Nat2Z.inj_add.
      rewrite Hrow_trip_nat by exact Hklt.
      reflexivity.
  }
  unfold trips_prefix_z.
  replace (Z.to_nat grid_rows_pre) with (length rows) by (rewrite Hlen_rows; reflexivity).
  rewrite Hprefix_spec by lia.
  rewrite firstn_all2 by lia.
  unfold nat_grid_of_z.
  rewrite Nat2Z.id.
  reflexivity.
Qed.
