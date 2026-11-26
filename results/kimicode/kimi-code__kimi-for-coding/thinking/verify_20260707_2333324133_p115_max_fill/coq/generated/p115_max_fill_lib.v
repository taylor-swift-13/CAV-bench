Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Arith.PeanoNat.
Require Import Lia.
From AUXLib Require Import ListLib.

Require Import p115_max_fill.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma Nat_sub_S_n_1 : forall n, Nat.sub (S n) 1%nat = n.
Proof.
  intros. simpl. rewrite Nat.sub_0_r. reflexivity.
Qed.

Lemma sum_z_nonneg : forall row,
  Forall (fun x => 0 <= x) row -> 0 <= sum_z row.
Proof.
  induction row; intros; simpl.
  - lia.
  - inversion H; subst. specialize (IHrow H3). lia.
Qed.

Lemma sum_z_app : forall l1 l2,
  sum_z (l1 ++ l2) = sum_z l1 + sum_z l2.
Proof.
  induction l1; intros; simpl; try lia.
  rewrite IHl1. lia.
Qed.

Lemma sum_z_singleton : forall x,
  sum_z (x :: nil) = x.
Proof.
  intros. simpl. lia.
Qed.

Lemma sum_z_firstn_full : forall row j,
  0 <= j <= Zlength row ->
  sum_z (firstn (Z.to_nat j) row) = row_sum_prefix_z row j.
Proof.
  intros. unfold row_sum_prefix_z. reflexivity.
Qed.

Lemma firstn_S_split : forall {A} (l : list A) n d,
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  intros A l. induction l; intros.
  - simpl in H. lia.
  - destruct n.
    + simpl. reflexivity.
    + pose proof (eq_refl : @firstn A (S (S n)) (a :: l) = a :: @firstn A (S n) l) as H1.
      pose proof (eq_refl : @firstn A (S n) (a :: l) = a :: @firstn A n l) as H2.
      pose proof (eq_refl : @nth A (S n) (a :: l) d = @nth A n l d) as H3.
      rewrite H1, H2, H3.
      rewrite (IHl n d) by (simpl in H; lia).
      reflexivity.
Qed.

Lemma row_sum_prefix_z_0 : forall row,
  row_sum_prefix_z row 0 = 0.
Proof.
  intros. unfold row_sum_prefix_z. simpl. reflexivity.
Qed.

Lemma row_sum_prefix_z_S : forall row j,
  0 <= j < Zlength row ->
  row_sum_prefix_z row (j + 1) = row_sum_prefix_z row j + Znth j row 0.
Proof.
  intros. unfold row_sum_prefix_z.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by
    (rewrite Z2Nat.inj_add by lia; simpl; lia).
  rewrite firstn_S_split with (d := 0) by (rewrite Zlength_correct in H; lia).
  rewrite sum_z_app, sum_z_singleton. unfold Znth. lia.
Qed.

Lemma row_sum_prefix_z_full : forall row,
  row_sum_prefix_z row (Zlength row) = sum_z row.
Proof.
  intros. unfold row_sum_prefix_z.
  replace (Z.to_nat (Zlength row)) with (length row).
  - rewrite firstn_all. reflexivity.
  - rewrite Zlength_correct. symmetry. apply Nat2Z.id.
Qed.

Lemma trips_prefix_z_0 : forall rows capacity,
  trips_prefix_z rows 0 capacity = 0.
Proof.
  intros. unfold trips_prefix_z. simpl. reflexivity.
Qed.

Lemma trips_prefix_z_S : forall rows i capacity,
  0 <= i < Zlength rows ->
  trips_prefix_z rows (i + 1) capacity =
    trips_prefix_z rows i capacity + row_trip_z (Znth i rows nil) capacity.
Proof.
  intros. unfold trips_prefix_z.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by
    (rewrite Z2Nat.inj_add by lia; simpl; lia).
  rewrite firstn_S_split with (d := nil) by (rewrite Zlength_correct in H; lia).
  rewrite map_app. simpl.
  rewrite fold_left_app. simpl.
  reflexivity.
Qed.

Lemma row_trip_z_pos : forall row capacity,
  0 < capacity ->
  sum_z row > 0 ->
  row_trip_z row capacity = Z.quot (sum_z row - 1) capacity + 1.
Proof.
  intros. unfold row_trip_z.
  destruct (sum_z row =? 0) eqn:E.
  - apply Z.eqb_eq in E. lia.
  - reflexivity.
Qed.

Lemma row_trip_z_zero : forall row capacity,
  0 < capacity ->
  sum_z row = 0 ->
  row_trip_z row capacity = 0.
Proof.
  intros. unfold row_trip_z.
  rewrite H0. simpl. reflexivity.
Qed.

Lemma fold_left_add_initial : forall l (a : nat),
  fold_left Nat.add l a = Nat.add a (fold_left Nat.add l 0%nat).
Proof.
  induction l as [|x l IHl]; intros acc; simpl.
  - auto.
  - rewrite (IHl (Nat.add acc x)).
    rewrite (IHl x).
    lia.
Qed.

Lemma nat_row_of_z_sum : forall row,
  Forall (fun x => 0 <= x <= 1) row ->
  sum_z row = Z.of_nat (fold_left Nat.add (map Z.to_nat row) 0%nat).
Proof.
  induction row; intros; simpl.
  - reflexivity.
  - inversion H; subst.
    rewrite IHrow by auto.
    assert (Hfold : fold_left Nat.add (map Z.to_nat row) (Z.to_nat a) =
                    Nat.add (Z.to_nat a) (fold_left Nat.add (map Z.to_nat row) 0%nat))
      by (apply fold_left_add_initial).
    rewrite Hfold.
    rewrite Nat2Z.inj_add.
    rewrite Z2Nat.id by lia.
    reflexivity.
Qed.

Lemma fold_left_add_map : forall {A} (f : A -> nat) (l : list A) (acc : nat),
  fold_left (fun acc x => (acc + f x)%nat) l acc =
    fold_left Nat.add (map f l) acc.
Proof.
  intros A f l. induction l as [|x l IHl]; intros acc; simpl; auto.
Qed.

Lemma In_Znth : forall {A} (d : A) (x : A) (l : list A),
  In x l -> exists i, 0 <= i < Zlength l /\ Znth i l d = x.
Proof.
  intros. apply In_nth with (d := d) in H.
  destruct H as [n [Hn Hx]].
  exists (Z.of_nat n). split.
  - rewrite Zlength_correct. lia.
  - unfold Znth. rewrite Nat2Z.id. apply Hx.
Qed.

Lemma count_water_sum_z : forall row,
  Forall (fun x => 0 <= x <= 1) row ->
  count_water (map Z.to_nat row) = Z.to_nat (sum_z row).
Proof.
  intros. unfold count_water.
  apply nat_row_of_z_sum in H.
  rewrite H. rewrite Nat2Z.id. reflexivity.
Qed.

Lemma Z_div_ceil : forall a b,
  0 < b -> 0 < a ->
  (a - 1) / b + 1 = (a + b - 1) / b.
Proof.
  intros.
  replace (a + b - 1) with ((a - 1) + 1 * b) by lia.
  rewrite Z.div_add by lia.
  lia.
Qed.

Lemma row_trip_z_nat : forall row capacity,
  0 < capacity <= 10 ->
  Forall (fun x => 0 <= x <= 1) row ->
  row_trip_z row capacity =
    Z.of_nat ((Z.to_nat (sum_z row) + Z.to_nat capacity - 1) / Z.to_nat capacity).
Proof.
  intros. destruct (Z.eq_dec (sum_z row) 0).
  - rewrite e. rewrite row_trip_z_zero by lia.
    replace (Z.to_nat 0) with 0%nat by reflexivity.
    simpl.
    assert (Nat.div (Nat.sub (Z.to_nat capacity) 1%nat) (Z.to_nat capacity) = 0%nat).
    { destruct (Z.to_nat capacity) eqn:Hc.
      - lia.
      - rewrite Nat_sub_S_n_1.
        apply Nat.div_small. lia.
    }
    rewrite H1. reflexivity.
  - assert (0 <= sum_z row).
    { apply sum_z_nonneg. eapply Forall_impl; [| apply H0].
      intros x [Hx _]. exact Hx. }
    assert (sum_z row > 0) by lia.
    rewrite row_trip_z_pos by lia.
    rewrite Nat2Z.inj_div.
    rewrite Nat2Z.inj_sub by nia.
    rewrite Nat2Z.inj_add.
    rewrite !Z2Nat.id by lia.
    rewrite Z.quot_div_nonneg by lia.
    rewrite Z_div_ceil by lia.
    lia.
Qed.

Lemma trips_prefix_z_nat : forall rows i capacity,
  0 <= i <= Zlength rows ->
  0 < capacity <= 10 ->
  (forall r, 0 <= r < i -> Forall (fun x => 0 <= x <= 1) (Znth r rows nil)) ->
  trips_prefix_z rows i capacity =
    Z.of_nat (fold_left Nat.add
      (map (fun row => Nat.div (Nat.sub (Nat.add (Z.to_nat (sum_z row)) (Z.to_nat capacity)) 1%nat) (Z.to_nat capacity))
        (firstn (Z.to_nat i) rows)) 0%nat).
Proof.
  intros rows i capacity Hi Hc Hcell.
  assert (Hnn: 0 <= i) by lia.
  remember (Z.to_nat i) as n eqn:Hn.
  assert (H : i = Z.of_nat n) by (rewrite Hn; symmetry; apply Z2Nat.id; lia).
  rewrite H in *.
  clear H Hn.
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1) in Hcell by
    (rewrite Nat2Z.inj_succ; reflexivity).
  induction n.
  - simpl. rewrite trips_prefix_z_0. reflexivity.
  - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite (trips_prefix_z_S rows (Z.of_nat n) capacity).
    + rewrite firstn_S_split with (n := n) (l := rows) (d := nil).
      * rewrite map_app.
        rewrite fold_left_app.
        simpl.
        rewrite IHn.
        2: { rewrite Zlength_correct in *. rewrite Nat2Z.inj_succ in *. lia. }
        2: { intros r Hr. apply Hcell. split; [lia |]. lia. }
        2: { lia. }
        rewrite row_trip_z_nat.
        2: { lia. }
        2: { apply Hcell. split; [lia |]. lia. }
        replace (Znth (Z.of_nat n) rows nil) with (nth n rows nil)
          by (unfold Znth; rewrite Nat2Z.id; reflexivity).
        rewrite Nat2Z.inj_add. reflexivity.
      * rewrite Zlength_correct in Hi. rewrite Nat2Z.inj_succ in *. lia.
    + rewrite Zlength_correct in *. rewrite Nat2Z.inj_succ in *. lia.
Qed.

Lemma trips_prefix_z_complete_spec : forall rows capacity,
  0 < capacity <= 10 ->
  (forall r, 0 <= r < Zlength rows -> Forall (fun x => 0 <= x <= 1) (Znth r rows nil)) ->
  trips_prefix_z rows (Zlength rows) capacity =
    Z.of_nat (required_trips_impl (nat_grid_of_z rows) (Z.to_nat capacity)).
Proof.
  intros. unfold required_trips_impl, nat_grid_of_z, nat_row_of_z.
  rewrite trips_prefix_z_nat.
  - f_equal.
    assert (Hfold : forall l acc,
      fold_left (fun acc well => (acc + (count_water well + Z.to_nat capacity - 1) / Z.to_nat capacity)%nat) l acc =
      fold_left Nat.add (map (fun well => (count_water well + Z.to_nat capacity - 1) / Z.to_nat capacity)%nat l) acc).
    { induction l as [|x l IHl]; intros acc; simpl; auto. }
    rewrite (Hfold _ 0%nat).
    assert (Hlen : Z.to_nat (Zlength rows) = length rows)
      by (rewrite Zlength_correct; apply Nat2Z.id).
    rewrite Hlen.
    rewrite firstn_all.
    rewrite map_map.
    f_equal. apply map_ext_in. intros row Hin.
    assert (Hex : exists r, 0 <= r < Zlength rows /\ Znth r rows nil = row).
    { apply In_Znth. auto. }
    destruct Hex as [r [Hr Hrow]].
    rewrite <- Hrow.
    rewrite count_water_sum_z by (apply H0; lia).
    reflexivity.
  - split; [apply Zlength_nonneg | reflexivity].
  - lia.
  - intros r Hr; apply H0; lia.
Qed.

Lemma problem_115_spec_z_eq : forall rows capacity out,
  0 < capacity <= 10 ->
  (forall r, 0 <= r < Zlength rows -> Forall (fun x => 0 <= x <= 1) (Znth r rows nil)) ->
  out = trips_prefix_z rows (Zlength rows) capacity ->
  problem_115_spec_z rows capacity out.
Proof.
  intros. unfold problem_115_spec_z, problem_115_spec.
  rewrite H1. rewrite trips_prefix_z_complete_spec by auto.
  rewrite Nat2Z.id.
  reflexivity.
Qed.
