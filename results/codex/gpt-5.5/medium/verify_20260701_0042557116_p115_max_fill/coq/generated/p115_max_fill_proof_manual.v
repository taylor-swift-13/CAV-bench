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
From SimpleC.EE.CAV.verify_20260701_0042557116_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260701_0042557116_p115_max_fill Require Import p115_max_fill_proof_auto.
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
  | Hrows : Zlength ?rows = ?n
    |- context[Znth ?c (Znth ?r ?rows nil) 0] =>
      rewrite (Znth_indep rows r nil __default__List_Z) by lia
  end.
  all: try match goal with
  | Hcell : forall r c : Z, _ -> _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_1 : max_fill_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_8_split_goal_2 : max_fill_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Proof.
  pre_process_default; try entailer!.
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
    unfold row_sum_prefix_z.
    simpl.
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
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  pose proof (PreH15 i j ltac:(repeat split; lia)).
  Exists row_ptr_2.
  entailer!.
  assert (Hsum: sum = sum_z (firstn (Z.to_nat j) (Znth i rows __default__List_Z))).
  { unfold row_sum_prefix_z in PreH20.
    rewrite (Znth_indep rows i nil __default__List_Z) in PreH20 by lia.
    exact PreH20. }
  unfold row_sum_prefix_z.
  assert (Hprefix_succ: forall (l : list Z) n d,
    (n < length l)%nat ->
    sum_z (firstn (S n) l) = sum_z (firstn n l) + nth n l d).
  { induction l as [|a l IH]; intros [|n] d Hlt; simpl in *; try lia.
    specialize (IH n d ltac:(lia)).
    lia. }
  assert (Hj : Z.to_nat (j + 1) = S (Z.to_nat j)) by lia.
  rewrite Hj.
  rewrite Hprefix_succ with (d:=0).
  - rewrite <- Hsum.
    unfold Znth.
    lia.
  - rewrite Zlength_correct in PreH16.
    rewrite <- (Znth_indep rows i nil __default__List_Z) by lia.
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
  unfold row_sum_prefix_z in *.
  rewrite (Znth_indep rows i nil __default__List_Z) in PreH20 by lia.
  rewrite PreH20.
  replace (Z.to_nat j) with (Z.to_nat grid_cols_pre) by lia.
  rewrite firstn_all2.
  - reflexivity.
  - rewrite <- (Znth_indep rows i nil __default__List_Z) by lia.
    rewrite Zlength_correct in PreH16.
    lia.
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
  all: try lia.
  assert (Hfirstn_succ: forall (A : Type) (l : list A) n d,
    (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
  { intros A l.
    induction l as [|a l IH]; intros [|n] d Hlt; simpl in *; try lia; auto.
    rewrite (IH n d) by lia.
    reflexivity. }
  unfold trips_prefix_z in *.
  rewrite PreH3.
  assert (HiS : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite HiS.
  rewrite Hfirstn_succ with (d:=nil).
  - rewrite map_app, fold_left_app.
    simpl.
    replace (row_trip_z (nth (Z.to_nat i) rows nil) capacity_pre) with 0.
    + lia.
    + unfold row_trip_z.
      assert (Hrow_sum: sum_z (nth (Z.to_nat i) rows nil) = sum).
      { unfold row_sum_prefix_z in PreH2.
        unfold Znth in PreH2.
        rewrite firstn_all2 in PreH2.
        - lia.
        - unfold Znth in PreH16.
          rewrite Zlength_correct in PreH16.
          lia. }
      rewrite Hrow_sum.
      destruct (Z.eqb sum 0) eqn:Hsum0.
      * reflexivity.
      * apply Z.eqb_neq in Hsum0.
        lia.
  - rewrite Zlength_correct in PreH12.
    lia.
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
  assert (Hfirstn_succ: forall (A : Type) (l : list A) n d,
    (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
  { intros A l.
    induction l as [|a l IH]; intros [|n] d Hlt; simpl in *; try lia; auto.
    rewrite (IH n d) by lia.
    reflexivity. }
  unfold trips_prefix_z in *.
  rewrite PreH3.
  assert (HiS : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite HiS.
  rewrite Hfirstn_succ with (d:=nil).
  - rewrite map_app, fold_left_app.
    simpl.
    replace (row_trip_z (nth (Z.to_nat i) rows nil) capacity_pre)
      with (((sum - 1) ÷ capacity_pre) + 1).
    + lia.
    + unfold row_trip_z.
      assert (Hrow_sum: sum_z (nth (Z.to_nat i) rows nil) = sum).
      { unfold row_sum_prefix_z in PreH2.
        unfold Znth in PreH2.
        rewrite firstn_all2 in PreH2.
        - lia.
        - unfold Znth in PreH16.
          rewrite Zlength_correct in PreH16.
          lia. }
      rewrite Hrow_sum.
      destruct (Z.eqb sum 0) eqn:Hsum0.
      * apply Z.eqb_eq in Hsum0.
        lia.
      * reflexivity.
  - rewrite Zlength_correct in PreH12.
    lia.
Qed.

Lemma proof_of_max_fill_entail_wit_7_split_goal_1 : max_fill_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_7 : max_fill_entail_wit_7.
Proof.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process_default; try entailer!.
  all: subst out; assert (Hi : i = grid_rows_pre) by lia; subst i.
  all: unfold problem_115_spec_z, problem_115_spec, required_trips_impl.
  all: change (nat_grid_of_z rows) with (map nat_row_of_z rows).
  all: unfold trips_prefix_z.
  all: rewrite firstn_all2 by (rewrite Zlength_correct in PreH10; lia).
  all: assert (Hrows_nonneg : Forall (fun row => Forall (fun x => 0 <= x) row) rows) by (
    apply Forall_forall; intros row Hrow_in;
    apply Forall_forall; intros x Hx_in;
    destruct (In_nth rows row nil Hrow_in) as [rn [Hrn Hrn_eq]];
    destruct (In_nth row x 0 Hx_in) as [cn [Hcn Hcn_eq]];
    pose proof (PreH13 (Z.of_nat rn) (Z.of_nat cn)) as Hcell;
    rewrite Zlength_correct in PreH10;
    assert (Hr_bounds : 0 <= Z.of_nat rn < grid_rows_pre) by lia;
    pose proof (PreH12 (Z.of_nat rn) Hr_bounds) as Hrow_len;
    unfold Znth in Hrow_len;
    rewrite Nat2Z.id in Hrow_len;
    rewrite (@nth_indep (list Z) rows rn __default__List_Z nil) in Hrow_len by lia;
    rewrite Hrn_eq in Hrow_len;
    rewrite Zlength_correct in Hrow_len;
    specialize (Hcell ltac:(repeat split; lia));
    destruct Hcell as [Hcell _];
    assert (Hzrow : Znth (Z.of_nat rn) rows __default__List_Z =
      nth rn rows __default__List_Z) by
      (unfold Znth; rewrite Nat2Z.id; reflexivity);
    rewrite Hzrow in Hcell;
    rewrite (@nth_indep (list Z) rows rn __default__List_Z nil) in Hcell by lia;
    rewrite Hrn_eq in Hcell;
    assert (Hzcell : Znth (Z.of_nat cn) row 0 = nth cn row 0) by
      (unfold Znth; rewrite Nat2Z.id; reflexivity);
    rewrite Hzcell in Hcell;
    rewrite Hcn_eq in Hcell;
    exact Hcell
  ).
  all: assert (Hsum_count : forall row acc,
    Forall (fun x => 0 <= x) row ->
    Z.of_nat (fold_left Nat.add (map Z.to_nat row) acc) =
      Z.of_nat acc + sum_z row) by (
    induction row as [|x xs IH]; intros acc Hnonneg; simpl;
    [lia| inversion Hnonneg as [|? ? Hx Hxs]; subst;
      specialize (IH (acc + Z.to_nat x)%nat Hxs);
      rewrite IH; rewrite Nat2Z.inj_add, Z2Nat.id by lia; lia]
  ).
  all: assert (Hrow_trip_nat : forall row,
    Forall (fun x => 0 <= x) row ->
    Z.to_nat (row_trip_z row capacity_pre) =
      ((count_water (nat_row_of_z row) + Z.to_nat capacity_pre - 1) /
        Z.to_nat capacity_pre)%nat) by (
    intros row Hnonneg;
    unfold row_trip_z, count_water, nat_row_of_z;
    pose proof (Hsum_count row 0%nat Hnonneg) as Hsum;
    simpl in Hsum;
    assert (Hsum_nonneg : 0 <= sum_z row) by
      (pose proof (Nat2Z.is_nonneg
        (fold_left Nat.add (map Z.to_nat row) 0%nat)); lia);
    destruct (Z.eqb (sum_z row) 0) eqn:Hzero;
    [ apply Z.eqb_eq in Hzero;
      assert (Hcount0 : fold_left Nat.add (map Z.to_nat row) 0%nat = 0%nat) by
        (apply Nat2Z.inj; rewrite Hsum; lia);
      rewrite Hcount0; simpl;
      symmetry; apply Nat.div_small; lia
    | apply Z.eqb_neq in Hzero;
      assert (Hsum_pos : 0 < sum_z row) by lia;
      rewrite Z.quot_div_nonneg by lia;
      apply Nat2Z.inj;
      rewrite Z2Nat.id by
        (apply Z.add_nonneg_nonneg; [apply Z.div_pos; lia | lia]);
      rewrite Nat2Z.inj_div;
      assert (Hnum :
        Z.of_nat
          ((fold_left Nat.add (map Z.to_nat row) 0%nat +
              Z.to_nat capacity_pre - 1)%nat) =
        sum_z row + capacity_pre - 1) by
        (rewrite Nat2Z.inj_sub by
          (pose proof (Nat2Z.is_nonneg
             (fold_left Nat.add (map Z.to_nat row) 0%nat)); lia);
         rewrite Nat2Z.inj_add;
         rewrite Hsum;
         rewrite Z2Nat.id by lia;
         lia);
      rewrite Hnum;
      replace (Z.of_nat (Z.to_nat capacity_pre)) with capacity_pre by
        (symmetry; apply Z2Nat.id; lia);
      replace (sum_z row + capacity_pre - 1)
        with ((sum_z row - 1) + 1 * capacity_pre) by lia;
      rewrite Z.div_add by lia;
      lia]
  ).
  all: assert (Hfold : forall rs accz accn,
    0 <= accz ->
    accz = Z.of_nat accn ->
    Forall (fun row => Forall (fun x => 0 <= x) row) rs ->
    Z.to_nat (fold_left Z.add (map (fun row => row_trip_z row capacity_pre) rs) accz) =
      fold_left Nat.add
        (map
          (fun row =>
            ((count_water (nat_row_of_z row) + Z.to_nat capacity_pre - 1) /
              Z.to_nat capacity_pre)%nat) rs)
        accn) by (
    induction rs as [|row rs IH]; intros accz accn Hacc_nonneg Hacc_eq Hnonneg; simpl;
    [subst; rewrite Nat2Z.id; reflexivity|];
    inversion Hnonneg as [|? ? Hrow_nonneg Hrs_nonneg]; subst;
    specialize (Hrow_trip_nat row Hrow_nonneg);
    assert (Htrip_nonneg : 0 <= row_trip_z row capacity_pre) by
    (unfold row_trip_z;
      destruct (Z.eqb (sum_z row) 0) eqn:Hsum_zero;
      [lia|
       pose proof (Hsum_count row 0%nat Hrow_nonneg) as Hsum;
       simpl in Hsum;
       apply Z.eqb_neq in Hsum_zero;
       assert (Hsum_pos : 0 < sum_z row) by
         (pose proof (Nat2Z.is_nonneg
           (fold_left Nat.add (map Z.to_nat row) 0%nat)); lia);
       rewrite Z.quot_div_nonneg by lia;
       apply Z.add_nonneg_nonneg; [apply Z.div_pos; lia | lia]]);
    eapply IH; [lia| | exact Hrs_nonneg];
    rewrite Nat2Z.inj_add;
    rewrite <- Hrow_trip_nat;
    rewrite Z2Nat.id by lia;
    lia
  ).
  all: assert (Hnatfold : forall rs acc,
    fold_left
      (fun acc well =>
        (acc + (count_water well + Z.to_nat capacity_pre - 1) /
          Z.to_nat capacity_pre)%nat)
      (map nat_row_of_z rs) acc =
    fold_left Nat.add
      (map
        (fun row =>
          ((count_water (nat_row_of_z row) + Z.to_nat capacity_pre - 1) /
            Z.to_nat capacity_pre)%nat) rs)
      acc) by
    (induction rs as [|row rs IH]; intros acc; simpl; [reflexivity|apply IH]).
  all: rewrite Hnatfold.
  all: pose proof (Hfold rows 0 0%nat ltac:(lia) eq_refl Hrows_nonneg) as Hfold0.
  all: rewrite <- Hfold0.
  all: reflexivity.
Qed.
