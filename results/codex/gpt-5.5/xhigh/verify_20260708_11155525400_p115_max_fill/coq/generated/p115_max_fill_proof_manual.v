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
From SimpleC.EE.CAV.verify_20260708_11155525400_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260708_11155525400_p115_max_fill Require Import p115_max_fill_proof_auto.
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

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  pre_process_default.
  Exists row_ptr_2.
  entailer!.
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
  Exists row_ptr_2.
  entailer!.
  - assert (Hstep : forall row j,
      0 <= j < Zlength row ->
      row_sum_prefix_z row (j + 1) = row_sum_prefix_z row j + Znth j row 0).
    {
      intros row k Hk.
      unfold row_sum_prefix_z.
      assert (Hsum_app : forall l1 l2,
        sum_z (l1 ++ l2) = sum_z l1 + sum_z l2).
      {
        induction l1 as [| a l1 IH]; intros l2; simpl; try lia.
        rewrite IH. lia.
      }
      assert (Hfirstn :
        firstn (Z.to_nat (k + 1)) row =
        firstn (Z.to_nat k) row ++ Znth k row 0 :: nil).
      {
        replace (firstn (Z.to_nat (k + 1)) row)
          with (sublist 0 (k + 1) row).
        2: { unfold sublist. rewrite skipn_O. reflexivity. }
        replace (firstn (Z.to_nat k) row) with (sublist 0 k row).
        2: { unfold sublist. rewrite skipn_O. reflexivity. }
        rewrite (sublist_split 0 (k + 1) k row) by lia.
        rewrite (sublist_single 0 k row) by lia.
        reflexivity.
      }
      rewrite Hfirstn.
      rewrite Hsum_app.
      simpl. lia.
    }
    rewrite PreH21.
    rewrite Hstep by lia.
    lia.
  - pose proof (PreH15 i j ltac:(repeat split; lia)) as Hcell.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    lia.
  - pose proof (PreH15 i j ltac:(repeat split; lia)) as Hcell.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    lia.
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
  assert (Hj : j = grid_cols_pre) by lia.
  subst j.
  split_pure_spatial.
  - rewrite sizeof_ptr.
    change ((grid_pre + i * 4) # Ptr |-> row_ptr)
      with (StorePtrAsElement.storeA grid_pre i row_ptr).
    change (IntArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    sep_apply (IntPtrArray2.missing_i_merge_to_full
      grid_pre i grid_rows_pre row_ptr rows (Znth i rows nil));
      [ | lia ].
    replace (replace_Znth i (Znth i rows nil) rows) with rows.
    2: { symmetry. apply replace_Znth_Znth. }
    cancel (IntPtrArray2.full grid_pre grid_rows_pre rows).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_3 : max_fill_entail_wit_6_1_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | |- ?lhs = trips_prefix_z ?rows_goal (?idx + 1) ?cap_goal =>
      assert (Hsum_zero : sum = 0) by lia;
      assert (Hrow_sum_full :
        row_sum_prefix_z (Znth i rows nil) grid_cols_pre =
        sum_z (Znth i rows nil))
      by (unfold row_sum_prefix_z;
          replace (Z.to_nat grid_cols_pre) with (length (Znth i rows nil));
          [rewrite firstn_all; reflexivity
          |rewrite <- PreH14; rewrite Zlength_correct; lia]);
      assert (Hrow_trip0 : row_trip_z (Znth i rows nil) capacity_pre = 0)
      by (unfold row_trip_z;
          assert (Hsumrow : sum_z (Znth i rows nil) = 0)
            by (rewrite <- Hrow_sum_full; rewrite <- PreH19; lia);
          rewrite Hsumrow; reflexivity);
      assert (Htrips_step : forall rows0 i0 cap,
        0 <= i0 < Zlength rows0 ->
        trips_prefix_z rows0 (i0 + 1) cap =
        trips_prefix_z rows0 i0 cap + row_trip_z (Znth i0 rows0 nil) cap)
      by (intros rows0 i0 cap Hi0;
          unfold trips_prefix_z;
          assert (Hfold_app : forall l acc x,
            fold_left Z.add (l ++ x :: nil) acc = fold_left Z.add l acc + x)
          by (induction l as [| a l IH]; intros acc x; simpl; [lia | rewrite IH; reflexivity]);
          assert (Hfirstn :
            firstn (Z.to_nat (i0 + 1)) rows0 =
            firstn (Z.to_nat i0) rows0 ++ Znth i0 rows0 nil :: nil)
          by (replace (firstn (Z.to_nat (i0 + 1)) rows0)
                with (sublist 0 (i0 + 1) rows0);
              [replace (firstn (Z.to_nat i0) rows0) with (sublist 0 i0 rows0);
               [rewrite (sublist_split 0 (i0 + 1) i0 rows0) by lia;
                rewrite (sublist_single nil i0 rows0) by lia; reflexivity
               |unfold sublist; rewrite skipn_O; reflexivity]
              |unfold sublist; rewrite skipn_O; reflexivity]);
          rewrite Hfirstn; rewrite map_app; simpl; rewrite Hfold_app; lia);
      rewrite Htrips_step by lia;
      rewrite Hrow_trip0;
      lia
  end.
  all: try lia.
  all: try assumption.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_4 : max_fill_entail_wit_6_2_split_goal_4.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | |- _ = trips_prefix_z _ _ _ =>
      assert (Hrow_sum_full :
        row_sum_prefix_z (Znth i rows nil) grid_cols_pre =
        sum_z (Znth i rows nil))
      by (unfold row_sum_prefix_z;
          replace (Z.to_nat grid_cols_pre) with (length (Znth i rows nil));
          [rewrite firstn_all; reflexivity
          |rewrite <- PreH14; rewrite Zlength_correct; lia]);
      assert (Hrow_trip :
        row_trip_z (Znth i rows nil) capacity_pre =
        Z.quot (sum - 1) capacity_pre + 1)
      by (unfold row_trip_z;
          assert (Hsumrow : sum_z (Znth i rows nil) = sum)
            by (rewrite <- Hrow_sum_full; rewrite <- PreH19; lia);
          rewrite Hsumrow;
          replace (Z.eqb sum 0) with false;
          [reflexivity | symmetry; apply Z.eqb_neq; lia]);
      assert (Htrips_step : forall rows0 i0 cap,
        0 <= i0 < Zlength rows0 ->
        trips_prefix_z rows0 (i0 + 1) cap =
        trips_prefix_z rows0 i0 cap + row_trip_z (Znth i0 rows0 nil) cap)
      by (intros rows0 i0 cap Hi0;
          unfold trips_prefix_z;
          assert (Hfold_app : forall l acc x,
            fold_left Z.add (l ++ x :: nil) acc = fold_left Z.add l acc + x)
          by (induction l as [| a l IH]; intros acc x; simpl; [lia | rewrite IH; reflexivity]);
          assert (Hfirstn :
            firstn (Z.to_nat (i0 + 1)) rows0 =
            firstn (Z.to_nat i0) rows0 ++ Znth i0 rows0 nil :: nil)
          by (replace (firstn (Z.to_nat (i0 + 1)) rows0)
                with (sublist 0 (i0 + 1) rows0);
              [replace (firstn (Z.to_nat i0) rows0) with (sublist 0 i0 rows0);
               [rewrite (sublist_split 0 (i0 + 1) i0 rows0) by lia;
                rewrite (sublist_single nil i0 rows0) by lia; reflexivity
               |unfold sublist; rewrite skipn_O; reflexivity]
              |unfold sublist; rewrite skipn_O; reflexivity]);
          rewrite Hfirstn; rewrite map_app; simpl; rewrite Hfold_app; lia);
      rewrite Htrips_step by lia;
      rewrite Hrow_trip;
      lia
  end.
  all: try match goal with
  | |- context[Z.quot _ _] =>
      assert (0 <= Z.quot (sum - 1) capacity_pre <= sum - 1)
        by (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia]);
      nia
  end.
  all: try lia.
  all: try assumption.
Qed.

Lemma proof_of_max_fill_entail_wit_7_split_goal_1 : max_fill_entail_wit_7_split_goal_1.
Proof. Abort.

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
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_8_split_goal_2 : max_fill_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_8_split_goal_3 : max_fill_entail_wit_8_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_8_split_goal_4 : max_fill_entail_wit_8_split_goal_4.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_8 : max_fill_entail_wit_8.
Proof.
  pre_process_default; try entailer!.
  all: assert (Hi : i = grid_rows_pre) by lia; subst i.
  - assert (Hcount_sum_acc : forall row acc,
      (forall c : Z, 0 <= c < Zlength row -> 0 <= Znth c row 0) ->
      Z.of_nat (fold_left Nat.add (map Z.to_nat row) acc) =
      Z.of_nat acc + sum_z row).
    {
      induction row as [| x xs IH]; intros acc Hnonneg; simpl.
      - lia.
      - assert (Hx_nonneg : 0 <= x).
        {
          specialize (Hnonneg 0).
          rewrite Zlength_cons in Hnonneg.
          rewrite Znth0_cons in Hnonneg.
          apply Hnonneg.
          rewrite Zlength_correct; lia.
        }
        assert (Htail_nonneg : forall c : Z,
          0 <= c < Zlength xs -> 0 <= Znth c xs 0).
        {
          intros c Hc.
          specialize (Hnonneg (c + 1)).
          rewrite Zlength_cons in Hnonneg.
          rewrite Znth_cons in Hnonneg by lia.
          replace (c + 1 - 1) with c in Hnonneg by lia.
          apply Hnonneg.
          rewrite Zlength_correct in Hc |- *; lia.
        }
        rewrite (IH (acc + Z.to_nat x)%nat Htail_nonneg).
        rewrite Nat2Z.inj_add.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hcount_sum : forall row,
      (forall c : Z, 0 <= c < Zlength row -> 0 <= Znth c row 0) ->
      Z.of_nat (count_water (nat_row_of_z row)) = sum_z row).
    {
      intros row Hnonneg.
      unfold count_water, nat_row_of_z.
      rewrite Hcount_sum_acc by exact Hnonneg.
      lia.
    }
    assert (Hrow_trip_nat : forall row,
      (forall c : Z, 0 <= c < Zlength row -> 0 <= Znth c row 0) ->
      Z.of_nat ((count_water (nat_row_of_z row) + Z.to_nat capacity_pre - 1) /
        Z.to_nat capacity_pre)%nat =
      row_trip_z row capacity_pre).
    {
      intros row Hnonneg.
      pose proof (Hcount_sum row Hnonneg) as Hsum.
      assert (HcapZ : Z.of_nat (Z.to_nat capacity_pre) = capacity_pre)
        by (apply Z2Nat.id; lia).
      assert (HcapNnz : (Z.to_nat capacity_pre <> 0)%nat).
      { intro Hzero. rewrite Hzero in HcapZ. simpl in HcapZ. lia. }
      unfold row_trip_z.
      destruct (Z.eqb (sum_z row) 0) eqn:Hsum_zero.
      + apply Z.eqb_eq in Hsum_zero.
        assert (Hwater0 : count_water (nat_row_of_z row) = 0%nat).
        {
          apply Nat2Z.inj.
          rewrite Hsum.
          rewrite Hsum_zero.
          reflexivity.
        }
        rewrite Hwater0.
        rewrite Nat.div_small; [reflexivity | lia].
      + apply Z.eqb_neq in Hsum_zero.
        rewrite Nat2Z.inj_div.
        rewrite Nat2Z.inj_sub by lia.
        rewrite Nat2Z.inj_add.
        rewrite HcapZ.
        rewrite Hsum.
        replace (Z.of_nat 1) with 1 by reflexivity.
        rewrite Z.quot_div_nonneg by lia.
        replace (sum_z row + capacity_pre - 1)
          with (1 * capacity_pre + (sum_z row - 1)) by lia.
        rewrite Z.div_add_l by lia.
        lia.
    }
    assert (Hfold_bridge_acc : forall rs accN accZ,
      Z.of_nat accN = accZ ->
      (forall r : Z,
        0 <= r < Zlength rs -> Zlength (Znth r rs nil) = grid_cols_pre) ->
      (forall r c : Z,
        (0 <= r < Zlength rs /\ 0 <= c) /\ c < grid_cols_pre ->
        0 <= Znth c (Znth r rs nil) 0 <= 1) ->
      Z.of_nat
        (fold_left
          (fun acc well =>
            let w := count_water well in
            (acc + (w + Z.to_nat capacity_pre - 1) /
              Z.to_nat capacity_pre)%nat)
          (map nat_row_of_z rs) accN) =
      fold_left Z.add (map (fun row => row_trip_z row capacity_pre) rs) accZ).
    {
      induction rs as [| row rs IH]; intros accN accZ Hacc Hlen Hcell; simpl.
      - exact Hacc.
      - assert (Hrow_nonneg : forall c : Z,
          0 <= c < Zlength row -> 0 <= Znth c row 0).
        {
          intros c Hc.
          destruct (Hcell 0 c) as [Hlo _].
          - assert (Hrow_len : Zlength row = grid_cols_pre).
            {
              specialize (Hlen 0).
              rewrite Znth0_cons in Hlen.
              apply Hlen.
              rewrite Zlength_cons, Zlength_correct; lia.
            }
            rewrite <- Hrow_len.
            rewrite Zlength_cons.
            rewrite Zlength_correct.
            repeat split; lia.
          - exact Hlo.
        }
        apply IH.
        + rewrite Nat2Z.inj_add.
          rewrite Hacc.
          rewrite Hrow_trip_nat by exact Hrow_nonneg.
          reflexivity.
        + intros r Hr.
          specialize (Hlen (r + 1)).
          rewrite Znth_cons in Hlen by lia.
          replace (r + 1 - 1) with r in Hlen by lia.
          apply Hlen.
          rewrite Zlength_cons; lia.
        + intros r c Hrc.
          specialize (Hcell (r + 1) c).
          rewrite Znth_cons in Hcell by lia.
          replace (r + 1 - 1) with r in Hcell by lia.
          apply Hcell.
          rewrite Zlength_cons; lia.
    }
    assert (Hout_full :
      out = trips_prefix_z rows (Zlength rows) capacity_pre).
    {
      rewrite PreH16.
      rewrite PreH10.
      reflexivity.
    }
    assert (Hspec_bridge :
      Z.of_nat
        (required_trips_impl (nat_grid_of_z rows) (Z.to_nat capacity_pre)) =
      trips_prefix_z rows (Zlength rows) capacity_pre).
    {
      unfold required_trips_impl, trips_prefix_z, nat_grid_of_z.
      replace (Z.to_nat (Zlength rows)) with (length rows)
        by (rewrite Zlength_correct; lia).
      rewrite firstn_all.
      apply Hfold_bridge_acc.
      + reflexivity.
      + intros r Hr.
        rewrite (Znth_indep rows r nil __default__List_Z) by lia.
        apply PreH12.
        rewrite PreH10 in Hr.
        exact Hr.
      + intros r c Hrc.
        assert (Hr_grid : 0 <= r < grid_rows_pre).
        { rewrite <- PreH10. tauto. }
        rewrite (Znth_indep rows r nil __default__List_Z) by lia.
        destruct Hrc as [[_ Hc0] Hc1].
        apply PreH13.
        split; [split; [exact Hr_grid | exact Hc0] | exact Hc1].
    }
    unfold problem_115_spec_z, problem_115_spec.
    apply Nat2Z.inj.
    rewrite Z2Nat.id by lia.
    rewrite Hout_full.
    symmetry.
    exact Hspec_bridge.
  - rewrite PreH16.
    reflexivity.
Qed.
