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
From SimpleC.EE.CAV.verify_20260804_22052831791_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260804_22052831791_p115_max_fill Require Import p115_max_fill_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p115_max_fill.
Local Open Scope sac.

(* ============================================================ *)
(* Safety witness 6: sum + Znth within INT bounds                *)
(* ============================================================ *)

Lemma proof_of_max_fill_safety_wit_6_split_goal_1 : max_fill_safety_wit_6_split_goal_1.
Proof.
  unfold max_fill_safety_wit_6_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  lia.
Qed.

Lemma proof_of_max_fill_safety_wit_6_split_goal_2 : max_fill_safety_wit_6_split_goal_2.
Proof.
  unfold max_fill_safety_wit_6_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  lia.
Qed.

Lemma proof_of_max_fill_safety_wit_6 : max_fill_safety_wit_6.
Proof.
  unfold max_fill_safety_wit_6.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - lia.
  - lia.
Qed.

(* ============================================================ *)
(* Safety witness 8: out + trip within INT bounds                *)
(* ============================================================ *)

Lemma proof_of_max_fill_safety_wit_8_split_goal_1 : max_fill_safety_wit_8_split_goal_1.
Proof.
  unfold max_fill_safety_wit_8_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  assert (out <= 100 * 100) by nia.
  assert (sum <= 100) by nia.
  assert (((sum - 1) / capacity_pre) + 1 <= sum) by
    (apply Z.quot_le_upper_bound; lia).
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8_split_goal_2 : max_fill_safety_wit_8_split_goal_2.
Proof.
  unfold max_fill_safety_wit_8_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Proof.
  unfold max_fill_safety_wit_8.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - assert (out <= 100 * 100) by nia.
    assert (sum <= 100) by nia.
    assert (((sum - 1) / capacity_pre) + 1 <= sum) by
      (apply Z.quot_le_upper_bound; lia).
    nia.
  - nia.
Qed.

(* ============================================================ *)
(* Safety witness 9: trip alone within INT bounds                *)
(* ============================================================ *)

Lemma proof_of_max_fill_safety_wit_9_split_goal_1 : max_fill_safety_wit_9_split_goal_1.
Proof.
  unfold max_fill_safety_wit_9_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  assert (sum <= 100) by nia.
  assert (((sum - 1) / capacity_pre) + 1 <= sum) by
    (apply Z.quot_le_upper_bound; lia).
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9_split_goal_2 : max_fill_safety_wit_9_split_goal_2.
Proof.
  unfold max_fill_safety_wit_9_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Proof.
  unfold max_fill_safety_wit_9.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - assert (sum <= 100) by nia.
    assert (((sum - 1) / capacity_pre) + 1 <= sum) by
      (apply Z.quot_le_upper_bound; lia).
    nia.
  - nia.
Qed.

(* ============================================================ *)
(* Entail witness 1: establish outer loop invariant at entry     *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_1_split_goal_1 : max_fill_entail_wit_1_split_goal_1.
Proof.
  unfold max_fill_entail_wit_1_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  unfold trips_prefix_z. simpl. reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_1_split_goal_2 : max_fill_entail_wit_1_split_goal_2.
Proof.
  unfold max_fill_entail_wit_1_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  auto.
Qed.

Lemma proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Proof.
  unfold max_fill_entail_wit_1.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - unfold trips_prefix_z. simpl. reflexivity.
  - auto.
Qed.

(* ============================================================ *)
(* Entail witness 2: split 2D array to get row pointer           *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof.
  unfold max_fill_entail_wit_2_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  apply PreH11; auto.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_2 : max_fill_entail_wit_2_split_goal_2.
Proof.
  unfold max_fill_entail_wit_2_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  auto.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_spatial : max_fill_entail_wit_2_split_goal_spatial.
Proof.
  unfold max_fill_entail_wit_2_split_goal_spatial.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
Qed.

Lemma proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Proof.
  unfold max_fill_entail_wit_2.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - apply PreH11; auto.
  - auto.
Qed.

(* ============================================================ *)
(* Entail witness 3: establish inner loop invariant at entry     *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_3_split_goal_1 : max_fill_entail_wit_3_split_goal_1.
Proof.
  unfold max_fill_entail_wit_3_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  rewrite PreH20.
  unfold row_sum_prefix_z. simpl. reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_3_split_goal_2 : max_fill_entail_wit_3_split_goal_2.
Proof.
  unfold max_fill_entail_wit_3_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  auto.
Qed.

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  unfold max_fill_entail_wit_3.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - rewrite PreH20. unfold row_sum_prefix_z. simpl. reflexivity.
  - auto.
Qed.

(* ============================================================ *)
(* Entail witness 4: maintain inner loop invariant               *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_4_split_goal_1 : max_fill_entail_wit_4_split_goal_1.
Proof.
  unfold max_fill_entail_wit_4_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  rewrite PreH21.
  unfold row_sum_prefix_z.
  (* Goal: sum_z (firstn (Z.to_nat j) (Znth i rows nil))
           + Znth j (Znth i rows nil) 0
           = sum_z (firstn (Z.to_nat (j+1)) (Znth i rows nil)) *)
  rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r.
  (* Now we need to relate firstn (S n) and firstn n + nth n *)
  remember (Znth i rows nil) as row.
  remember (Z.to_nat j) as n.
  assert (n < length row)%nat as Hlen_nat.
  { rewrite Zlength_correct in PreH19. rewrite Heqrow in PreH19. lia. }
  clear Heqn Heqrow.
  revert row Hlen_nat.
  induction n as [|n' IH]; intros row Hlen; simpl.
  - destruct row; simpl; [lia|]. lia.
  - destruct row; simpl in *; [lia|].
    rewrite IH; [|lia].
    simpl. lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_2 : max_fill_entail_wit_4_split_goal_2.
Proof.
  unfold max_fill_entail_wit_4_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  assert (Znth j (Znth i rows nil) 0 <= 1) as Hbound.
  { apply PreH18. split; [|split]; lia. }
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4_split_goal_3 : max_fill_entail_wit_4_split_goal_3.
Proof.
  unfold max_fill_entail_wit_4_split_goal_3.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  assert (0 <= Znth j (Znth i rows nil) 0) as Hbound.
  { apply PreH18. split; [|split]; lia. }
  lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  unfold max_fill_entail_wit_4.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - rewrite PreH21.
    unfold row_sum_prefix_z.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    remember (Znth i rows nil) as row.
    remember (Z.to_nat j) as n.
    assert (n < length row)%nat as Hlen_nat.
    { rewrite Zlength_correct in PreH19. rewrite Heqrow in PreH19. lia. }
    clear Heqn Heqrow.
    revert row Hlen_nat.
    induction n as [|n' IH]; intros row Hlen; simpl.
    + destruct row; simpl; [lia|]. lia.
    + destruct row; simpl in *; [lia|].
      rewrite IH; [|lia].
      simpl. lia.
  - assert (Znth j (Znth i rows nil) 0 <= 1) as Hbound.
    { apply PreH18. split; [|split]; lia. }
    lia.
  - assert (0 <= Znth j (Znth i rows nil) 0) as Hbound.
    { apply PreH18. split; [|split]; lia. }
    lia.
Qed.

(* ============================================================ *)
(* Entail witness 5: exit inner loop, recombine to full 2D array *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_5_split_goal_1 : max_fill_entail_wit_5_split_goal_1.
Proof.
  unfold max_fill_entail_wit_5_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  rewrite PreH21.
  assert (j = grid_cols_pre) by lia. subst j.
  reflexivity.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_2 : max_fill_entail_wit_5_split_goal_2.
Proof.
  unfold max_fill_entail_wit_5_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  auto.
Qed.

Lemma proof_of_max_fill_entail_wit_5_split_goal_spatial : max_fill_entail_wit_5_split_goal_spatial.
Proof.
  unfold max_fill_entail_wit_5_split_goal_spatial.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
Qed.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  unfold max_fill_entail_wit_5.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - rewrite PreH21.
    assert (j = grid_cols_pre) by lia. subst j.
    reflexivity.
  - auto.
Qed.

(* ============================================================ *)
(* Entail witness 6_1: if sum > 0, update out                    *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_1 : max_fill_entail_wit_6_1_split_goal_1.
Proof.
  unfold max_fill_entail_wit_6_1_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  rewrite PreH17.
  (* out + ((sum-1)/capacity + 1) = trips_prefix_z(rows, i+1, capacity) *)
  (* We know out = trips_prefix_z(rows, i, capacity) *)
  (* And sum = row_sum_prefix_z(rows[i], grid_cols_pre) = sum_z(rows[i]) *)
  (* So row_trip_z(rows[i], capacity) = (sum - 1)/capacity + 1 since sum > 0 *)
  (* And trips_prefix_z(rows, i+1, capacity) = trips_prefix_z(rows, i, capacity) + row_trip_z(rows[i], capacity) *)
  unfold trips_prefix_z.
  rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r.
  remember (Z.to_nat i) as n.
  revert rows.
  induction n as [|n' IH]; intros rows.
  - destruct rows; simpl; [lia|].
    simpl. rewrite PreH18.
    unfold row_trip_z.
    unfold row_sum_prefix_z in PreH18.
    rewrite Z2Nat.id in PreH18.
    2: { rewrite Zlength_correct in PreH16. rewrite PreH16. apply Zlength_nonneg. }
    (* sum = sum_z(firstn (Z.to_nat grid_cols_pre) rows[0]) *)
    (* But we also know from PreH19 that Zlength(rows[0]) = grid_cols_pre, so firstn gets all elements *)
    (* and sum = sum_z(rows[0]) *)
    rewrite firstn_all in PreH18.
    (* Now sum = sum_z(rows[0]), and sum > 0 *)
    destruct (sum_z (Znth 0 rows nil) =? 0) eqn:Hzero.
    + apply Z.eqb_eq in Hzero. rewrite Hzero in PreH18. lia.
    + reflexivity.
  - destruct rows; simpl in *; [lia|].
    rewrite IH; [|lia].
    simpl. rewrite fold_left_app. simpl. lia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_2 : max_fill_entail_wit_6_1_split_goal_2.
Proof.
  unfold max_fill_entail_wit_6_1_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  assert (sum <= grid_cols_pre) by nia.
  assert (out <= i * grid_cols_pre) by nia.
  assert (capacity_pre >= 1) by lia.
  assert (((sum - 1) / capacity_pre) + 1 <= sum) by
    (apply Z.quot_le_upper_bound; lia).
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_3 : max_fill_entail_wit_6_1_split_goal_3.
Proof.
  unfold max_fill_entail_wit_6_1_split_goal_3.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  assert (out >= 0) by lia.
  assert (sum >= 1) by lia.
  assert (capacity_pre >= 1) by lia.
  assert (((sum - 1) / capacity_pre) + 1 >= 0) by nia.
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1_split_goal_4 : max_fill_entail_wit_6_1_split_goal_4.
Proof.
  unfold max_fill_entail_wit_6_1_split_goal_4.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  auto.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  unfold max_fill_entail_wit_6_1.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - rewrite PreH17.
    unfold trips_prefix_z.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    remember (Z.to_nat i) as n.
    revert rows.
    induction n as [|n' IH]; intros rows.
    + destruct rows; simpl; [lia|].
      simpl. rewrite PreH18.
      unfold row_trip_z.
      unfold row_sum_prefix_z in PreH18.
      rewrite Z2Nat.id in PreH18.
      2: { rewrite Zlength_correct in PreH16. rewrite PreH16. apply Zlength_nonneg. }
      rewrite firstn_all in PreH18.
      destruct (sum_z (Znth 0 rows nil) =? 0) eqn:Hzero.
      * apply Z.eqb_eq in Hzero. rewrite Hzero in PreH18. lia.
      * reflexivity.
    + destruct rows; simpl in *; [lia|].
      rewrite IH; [|lia].
      simpl. rewrite fold_left_app. simpl. lia.
  - assert (sum <= grid_cols_pre) by nia.
    assert (out <= i * grid_cols_pre) by nia.
    assert (capacity_pre >= 1) by lia.
    assert (((sum - 1) / capacity_pre) + 1 <= sum) by
      (apply Z.quot_le_upper_bound; lia).
    nia.
  - assert (out >= 0) by lia.
    assert (sum >= 1) by lia.
    assert (capacity_pre >= 1) by lia.
    assert (((sum - 1) / capacity_pre) + 1 >= 0) by nia.
    nia.
  - auto.
Qed.

(* ============================================================ *)
(* Entail witness 6_2: if sum <= 0, don't update out             *)
(* ============================================================ *)

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof.
  unfold max_fill_entail_wit_6_2_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  rewrite PreH17.
  assert (sum = 0) by lia.
  rewrite H in PreH18.
  unfold row_sum_prefix_z in PreH18.
  (* sum = 0 = sum_z(firstn (Z.to_nat grid_cols_pre) (Znth i rows nil)) *)
  (* Since all elements are 0/1, this implies all elements are 0 *)
  unfold trips_prefix_z.
  rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r.
  remember (Z.to_nat i) as n.
  revert rows.
  induction n as [|n' IH]; intros rows.
  - destruct rows; simpl; [lia|].
    simpl.
    unfold row_trip_z.
    unfold row_sum_prefix_z in PreH18.
    rewrite Z2Nat.id in PreH18.
    2: { rewrite Zlength_correct in PreH16. lia. }
    rewrite firstn_all in PreH18.
    rewrite PreH18. reflexivity.
  - destruct rows; simpl in *; [lia|].
    rewrite IH; [|lia].
    simpl. rewrite fold_left_app. simpl. lia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof.
  unfold max_fill_entail_wit_6_2_split_goal_2.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof.
  unfold max_fill_entail_wit_6_2_split_goal_3.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  auto.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  unfold max_fill_entail_wit_6_2.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - rewrite PreH17.
    assert (sum = 0) by lia.
    rewrite H in PreH18.
    unfold row_sum_prefix_z in PreH18.
    unfold trips_prefix_z.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    remember (Z.to_nat i) as n.
    revert rows.
    induction n as [|n' IH]; intros rows.
    + destruct rows; simpl; [lia|].
      simpl.
      unfold row_trip_z.
      unfold row_sum_prefix_z in PreH18.
      rewrite Z2Nat.id in PreH18.
      2: { rewrite Zlength_correct in PreH16. lia. }
      rewrite firstn_all in PreH18.
      rewrite PreH18. reflexivity.
    + destruct rows; simpl in *; [lia|].
      rewrite IH; [|lia].
      simpl. rewrite fold_left_app. simpl. lia.
  - nia.
  - auto.
Qed.

(* ============================================================ *)
(* Return witness 1: connect trips_prefix_z to problem_115_spec_z *)
(* ============================================================ *)

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof.
  unfold max_fill_return_wit_1_split_goal_1.
  intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  unfold problem_115_spec_z, problem_115_spec.
  rewrite PreH15.
  assert (i = grid_rows_pre) by lia. subst i.
  rewrite PreH10.
  (* Goal: Z.to_nat (trips_prefix_z rows grid_rows_pre capacity_pre) =
           required_trips_impl (nat_grid_of_z rows) (Z.to_nat capacity_pre) *)
  unfold trips_prefix_z.
  rewrite Z2Nat.id.
  2: { rewrite Zlength_correct in PreH10. rewrite PreH10. apply Zlength_nonneg. }
  rewrite firstn_all.
  unfold required_trips_impl.
  induction rows as [|row rows IH]; simpl.
  - reflexivity.
  - unfold nat_grid_of_z. simpl.
    unfold nat_row_of_z.
    rewrite IH.
    f_equal.
    unfold row_trip_z.
    destruct (sum_z row =? 0) eqn:Hzero.
    + apply Z.eqb_eq in Hzero.
      rewrite Hzero.
      (* count_water (map Z.to_nat row) = 0 *)
      assert (count_water (map Z.to_nat row) = 0%nat).
      { clear -Hzero.
        induction row; simpl; auto.
        rewrite Z2Nat.id in Hzero by lia.
        lia. }
      rewrite H. reflexivity.
    + apply Z.eqb_neq in Hzero.
      assert (sum_z row > 0) by lia.
      (* row_trip_z = Z.quot (sum_z row - 1) capacity_pre + 1 *)
      rewrite Z2Nat.inj_add by (apply Z.quot_nonneg; lia).
      rewrite Z2Nat.inj_quot.
      * rewrite Z2Nat.inj_sub by lia.
        rewrite Nat2Z.id.
        rewrite Nat2Z.id at 1.
        (* sum_z row = Z.of_nat (count_water (map Z.to_nat row)) *)
        assert (sum_z row = Z.of_nat (count_water (map Z.to_nat row))) as Hsum.
        { clear -PreH18.
          induction row; simpl; auto.
          rewrite IHrow.
          rewrite Z2Nat.id by lia.
          reflexivity. }
        rewrite Hsum.
        assert (count_water (map Z.to_nat row) > 0)%nat.
        { rewrite <- Hsum. lia. }
        rewrite Nat.sub_add.
        -- rewrite Nat.add_sub.
           rewrite Nat.add_comm.
           rewrite <- Nat.div_add by lia.
           f_equal. lia.
        -- lia.
      * lia.
      * lia.
Qed.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  unfold max_fill_return_wit_1.
  intros.
  left; intros.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  - apply proof_of_max_fill_return_wit_1_split_goal_1 with
      (capacity_pre := capacity_pre) (grid_cols_pre := grid_cols_pre) (grid_rows_pre := grid_rows_pre)
      (rows := rows) (out := out) (i := i)
      (__default__List_Z := __default__List_Z); auto.
  - asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
Qed.