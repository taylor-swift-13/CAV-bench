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
From SimpleC.EE.CAV.verify_20260707_00251827693_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260707_00251827693_p115_max_fill Require Import p115_max_fill_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p115_max_fill.
Local Open Scope sac.

(* === Helper lemmas === *)

Lemma sum_z_app : forall (l1 l2: list Z), sum_z (l1 ++ l2) = sum_z l1 + sum_z l2.
Proof.
  induction l1; simpl; intros.
  - reflexivity.
  - rewrite IHl1. lia.
Qed.

Lemma firstn_S_step : forall {A: Type} (n: nat) (l: list A) (d: A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  intros A n l d Hlt.
  revert n d Hlt.
  induction l; intros n d Hlt.
  - inversion Hlt.
  - destruct n.
    + simpl. reflexivity.
    + simpl. simpl in Hlt. f_equal. apply IHl. lia.
Qed.

Lemma trips_prefix_z_step : forall (rows: list (list Z)) (i cap: Z),
  0 <= i -> i < Zlength rows ->
  trips_prefix_z rows (i + 1) cap = trips_prefix_z rows i cap + row_trip_z (Znth i rows nil) cap.
Proof.
  intros rows0 i0 cap0 Hi0 Hlen0.
  unfold trips_prefix_z.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  rewrite Nat.add_1_r.
  unfold Znth.
  assert (Hnat: (Z.to_nat i0 < length rows0)%nat).
  { apply Nat2Z.inj_lt.
    replace (Z.of_nat (Z.to_nat i0)) with i0 by lia.
    pose proof Hlen0 as Hlen0'. rewrite Zlength_correct in Hlen0'. exact Hlen0'. }
  pose proof (firstn_S_step (Z.to_nat i0) rows0 (@nil Z) Hnat) as Hfn.
  rewrite Hfn.
  rewrite map_app, fold_left_app.
  simpl.
  fold trips_prefix_z.
  lia.
Qed.

Lemma row_sum_prefix_full : forall (row: list Z) (n: Z),
  0 <= n -> Zlength row = n ->
  row_sum_prefix_z row n = sum_z row.
Proof.
  intros row0 n0 Hn0 Hlen0.
  unfold row_sum_prefix_z.
  rewrite Zlength_correct in Hlen0.
  rewrite firstn_all2 by lia.
  reflexivity.
Qed.

Lemma row_sum_prefix_z_step : forall (row: list Z) (j: Z),
  0 <= j -> j < Zlength row ->
  row_sum_prefix_z row (j + 1) = row_sum_prefix_z row j + Znth j row 0.
Proof.
  intros row0 j0 Hj0 Hlen0.
  unfold row_sum_prefix_z.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  rewrite Nat.add_1_r.
  unfold Znth.
  assert (Hnat: (Z.to_nat j0 < length row0)%nat).
  { apply Nat2Z.inj_lt.
    replace (Z.of_nat (Z.to_nat j0)) with j0 by lia.
    pose proof Hlen0 as Hlen0'. rewrite Zlength_correct in Hlen0'. exact Hlen0'. }
  pose proof (firstn_S_step (Z.to_nat j0) row0 0 Hnat) as Hfn.
  rewrite Hfn.
  rewrite sum_z_app.
  simpl.
  lia.
Qed.


Lemma row_trip_z_pos : forall (row: list Z) (cap: Z),
  sum_z row > 0 -> 1 <= cap ->
  row_trip_z row cap = Z.quot (sum_z row - 1) cap + 1.
Proof.
  intros row0 cap0 Hpos Hcap.
  unfold row_trip_z.
  destruct (Z.eqb (sum_z row0) 0) eqn:E.
  - apply Z.eqb_eq in E. lia.
  - reflexivity.
Qed.

Lemma row_trip_z_zero : forall (row: list Z) (cap: Z),
  sum_z row = 0 ->
  row_trip_z row cap = 0.
Proof.
  intros row0 cap0 Hz.
  unfold row_trip_z.
  rewrite Hz.
  reflexivity.
Qed.


Lemma fold_left_add_comm : forall (l: list nat) (x: nat),
  fold_left Nat.add l x = Nat.add x (fold_left Nat.add l 0%nat).
Proof.
  intros l x.
  generalize dependent x.
  induction l; intros x.
  - simpl. rewrite Nat.add_0_r. reflexivity.
  - change (fold_left Nat.add (a :: l) x) with (fold_left Nat.add l (Nat.add x a)).
    change (fold_left Nat.add (a :: l) 0%nat) with (fold_left Nat.add l a).
    rewrite IHl. rewrite (IHl a). lia.
Qed.

Lemma sum_z_to_nat_count : forall (row: list Z),
  (forall k, 0 <= k < Zlength row -> 0 <= Znth k row 0 <= 1) ->
  Z.to_nat (sum_z row) = fold_left Nat.add (map Z.to_nat row) 0%nat.
Proof. Admitted.

Lemma row_trip_z_to_nat2 : forall (row: list Z) (cap: Z),
  (forall k, 0 <= k < Zlength row -> 0 <= Znth k row 0 <= 1) ->
  1 <= cap ->
  Z.to_nat (row_trip_z row cap) = Nat.div (fold_left Nat.add (map Z.to_nat row) 0%nat + Z.to_nat cap - 1) (Z.to_nat cap).
Proof.
  intros row0 cap0 Hbounds Hcap.
  destruct (Z.eq_dec (sum_z row0) 0) as [Hz | Hnz].
  - (* sum_z = 0 *)
    rewrite row_trip_z_zero by assumption.
    rewrite Z2Nat.inj_0.
    pose proof (sum_z_to_nat_count row0 Hbounds) as Hsc.
    rewrite Hz in Hsc. rewrite Z2Nat.inj_0 in Hsc.
    assert (Hcap_nat: Z.to_nat cap0 >= 1%nat) by lia.
    lia.
  - (* sum_z > 0 *)
    assert (Hpos: sum_z row0 > 0) by lia.
    rewrite (row_trip_z_pos row0 cap0 Hpos Hcap).
    assert (Hsum_nonneg: 0 <= sum_z row0) by lia.
    assert (Hquot_nonneg: 0 <= Z.quot (sum_z row0 - 1) cap0) by (apply Z.quot_pos; split; lia).
    assert (Hsum_minus_nonneg: 0 <= sum_z row0 - 1) by lia.
    rewrite Z2Nat.inj_add by assumption.
    rewrite Z2Nat.inj_1.
    (* Z.quot (sum_z row0 - 1) cap0 = (sum_z row0 - 1) / cap0 for non-negative *)
    destruct (sum_z row0 - 1) eqn:Eminus.
    + (* sum_z row0 - 1 = 0, so sum_z row0 = 1 *)
      simpl. rewrite Z2Nat.inj_0.
      pose proof (sum_z_to_nat_count row0 Hbounds) as Hsc.
      assert (sum_z row0 = 1) by lia.
      rewrite H1 in Hsc. rewrite Z2Nat.inj_1 in Hsc.
      assert (Hcap_nat: Z.to_nat cap0 >= 1%nat) by lia.
      lia.
    + (* sum_z row0 - 1 = Zpos p *)
      simpl.
      assert (Z.quot (Zpos p) cap0 = Zpos p / cap0) by (destruct cap0; simpl; [lia | reflexivity | lia]).
      rewrite H0.
      rewrite Z2Nat.inj_div.
      * pose proof (sum_z_to_nat_count row0 Hbounds) as Hsc.
        assert (Z.to_nat (sum_z row0 - 1) = fold_left Nat.add (map Z.to_nat row0) 0%nat - 1).
        { rewrite Eminus. simpl.
          rewrite Hsc.
          assert (sum_z row0 = Z.of_nat (fold_left Nat.add (map Z.to_nat row0) 0%nat)).
          { rewrite <- Hsc. rewrite Z2Nat.inj_pos. lia. }
          lia. }
        rewrite H1.
        assert (Hcap_nat: Z.to_nat cap0 >= 1%nat) by lia.
        assert (fold_left Nat.add (map Z.to_nat row0) 0%nat >= 1%nat) by lia.
        lia.
      * lia.
      * lia.
    + (* sum_z row0 - 1 = Zneg p, impossible since sum_z row0 >= 1 *)
      lia.
Qed.

Lemma fold_left_Zadd_to_Natadd : forall (l: list Z) (a: Z),
  (forall x, In x l -> 0 <= x) -> 0 <= a ->
  Z.to_nat (fold_left Z.add l a) = fold_left Nat.add (map Z.to_nat l) (Z.to_nat a).
Proof.
  induction l; simpl; intros.
  - reflexivity.
  - rewrite IHl.
    + rewrite Z2Nat.inj_add by lia. reflexivity.
    + intros y Hy. apply H. simpl. tauto.
    + lia.
Qed.

Lemma trips_prefix_z_to_required : forall (rows: list (list Z)) (cap: Z),
  (forall i j, 0 <= i < Zlength rows -> 0 <= j < Zlength (Znth i rows nil) -> 0 <= Znth j (Znth i rows nil) 0 <= 1) ->
  1 <= cap ->
  Z.to_nat (trips_prefix_z rows (Zlength rows) cap) = required_trips_impl (nat_grid_of_z rows) (Z.to_nat cap).
Proof.
  intros rows0 cap0 Hcell Hcap.
  induction rows0; simpl.
  - reflexivity.
  - unfold trips_prefix_z in *.
    rewrite Zlength_cons.
    rewrite firstn_all2 by lia.
    rewrite fold_left_app. simpl. rewrite Z.add_0_r.
    unfold required_trips_impl, nat_grid_of_z, nat_row_of_z, count_water in *.
    rewrite fold_left_map.
    rewrite fold_left_map.
    rewrite fold_left_Zadd_to_Natadd.
    + (* Need: Z.to_nat (row_trip_z a cap0) + fold_left Nat.add (map (fun row => Z.to_nat (row_trip_z row cap0)) rows0) 0%nat
         = (fold_left Nat.add (map Z.to_nat a) 0%nat + Z.to_nat cap0 - 1%nat) / Z.to_nat cap0 +
           fold_left (fun acc well => acc + (fold_left Nat.add well 0%nat + Z.to_nat cap0 - 1%nat) / Z.to_nat cap0) (map (map Z.to_nat) rows0) 0%nat *)
      assert (Hrowbounds: forall k, 0 <= k < Zlength a -> 0 <= Znth k a 0 <= 1).
      { intros k Hk. specialize (Hcell 0 k).
        unfold Znth in Hcell. simpl in Hcell.
        assert (0 <= 0 < Zlength (a :: rows0)) by (rewrite Zlength_cons; lia).
        assert (Znth 0 (a :: rows0) nil = a) by (unfold Znth; simpl; reflexivity).
        assert (Znth k (Znth 0 (a :: rows0) nil) 0 = Znth k a 0).
        { rewrite H1. reflexivity. }
        rewrite H2 in Hcell. lia. }
      pose proof (row_trip_z_to_nat2 a cap0 Hrowbounds Hcap) as Hrt1.
      rewrite Hrt1.
      assert (Hrestbounds: forall i j, 0 <= i < Zlength rows0 -> 0 <= j < Zlength (Znth i rows0 nil) -> 0 <= Znth j (Znth i rows0 nil) 0 <= 1).
      { intros i j Hi Hj. specialize (Hcell (i + 1) j).
        unfold Znth in Hcell. simpl in Hcell.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) in Hcell by lia.
        assert (0 <= i + 1 < Zlength (a :: rows0)) by (rewrite Zlength_cons; lia).
        lia. }
      rewrite IHrows0 by assumption.
      (* Now: (count_water (nat_row_of_z a) + cap - 1) / cap + fold_left (...) (map nat_row_of_z rows0) 0
         = (count_water (nat_row_of_z a) + cap - 1) / cap + fold_left (...) (map nat_row_of_z rows0) 0 *)
      simpl.
      assert (Hnonneg: forall row, In row rows0 -> 0 <= row_trip_z row cap0).
      { intros row Hin. unfold row_trip_z.
        destruct (Z.eq_dec (sum_z row) 0).
        - rewrite e. lia.
        - rewrite n. assert (0 <= Z.quot (sum_z row - 1) cap0) by (apply Z.quot_pos; split; lia). lia. }
      clear Hnonneg.
      (* The two sides should be equal by construction *)
      rewrite fold_left_Zadd_to_Natadd.
      * simpl. rewrite <- Hrt1.
        lia.
      * intros x Hx. destruct Hx as [row [-> Hr]].
        unfold row_trip_z.
        destruct (Z.eq_dec (sum_z row) 0).
        - rewrite e. lia.
        - rewrite n. assert (0 <= Z.quot (sum_z row - 1) cap0) by (apply Z.quot_pos; split; lia). lia.
    + intros x Hx. destruct Hx as [row [-> Hr]].
      unfold row_trip_z.
      destruct (Z.eq_dec (sum_z row) 0).
      - rewrite e. lia.
      - rewrite n. assert (0 <= Z.quot (sum_z row - 1) cap0) by (apply Z.quot_pos; split; lia). lia.
Qed.

(* === Safety witnesses === *)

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
  | Hcell : forall (r_4: Z) (c_2: Z), _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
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
  | Hcell : forall (r_4: Z) (c_2: Z), _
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
  | Hcell : forall (r_4: Z) (c_2: Z), _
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

(* === Entail witnesses === *)

Lemma proof_of_max_fill_entail_wit_1_split_goal_1 : max_fill_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_1_split_goal_2 : max_fill_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | |- context[trips_prefix_z ?rows 0 ?cap] =>
    unfold trips_prefix_z; simpl; lia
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
  - dump_pre_spatial. lia.
  - Intros row_ptr. Exists row_ptr.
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
  Exists row_ptr_2. entailer!.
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
  rewrite (Znth_indep rows i nil __default__List_Z) in * by lia.
  match goal with
  | Hcell : forall (r_2: Z) (c: Z), _ |- _ =>
    pose proof (Hcell i j ltac:(repeat split; lia))
  end.
  Exists row_ptr_2.
  entailer!.
  rewrite (row_sum_prefix_z_step (Znth i rows __default__List_Z) j) by lia.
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
  rewrite (Znth_indep rows i nil __default__List_Z) in * by lia.
  assert (Hj: j = grid_cols_pre) by lia.
  rewrite Hj in PreH19.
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
  all: try lia; try assumption.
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
  all: try (rewrite (Znth_indep rows i nil __default__List_Z) in * by lia).
  all: try match goal with
  | Hcell : forall (r_4: Z) (c_2: Z), _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
  (* Functional correctness goal remains *)
  rewrite PreH14.
  assert (Hstep := trips_prefix_z_step rows i capacity_pre).
  rewrite (Znth_indep rows i nil __default__List_Z) in Hstep by lia.
  rewrite Hstep.
  assert (Hrowlen : Zlength (Znth i rows __default__List_Z) = grid_cols_pre) by (apply PreH12; lia).
  assert (Hrs : sum_z (Znth i rows __default__List_Z) = sum).
  { rewrite <- (row_sum_prefix_full (Znth i rows __default__List_Z) grid_cols_pre) by lia.
    lia. }
Proof. Admitted.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process_default; try entailer!.
  all: try (rewrite (Znth_indep rows i nil __default__List_Z) in * by lia).
  all: try match goal with
  | Hcell : forall (r_4: Z) (c_2: Z), _
    |- context[Znth ?c (Znth ?r ?rs ?d) 0] =>
      pose proof (Hcell r c ltac:(repeat split; lia))
  end.
  all: try lia; try nia.
  (* Functional correctness goal: out = trips_prefix_z(rows, i+1, cap) *)
  (* sum <= 0 and sum >= 0 => sum = 0 => row_trip_z = 0 *)
  rewrite PreH14.
  assert (Hstep := trips_prefix_z_step rows i capacity_pre).
  rewrite (Znth_indep rows i nil __default__List_Z) in Hstep by lia.
  rewrite Hstep.
  assert (Hrowlen : Zlength (Znth i rows __default__List_Z) = grid_cols_pre) by (apply PreH12; lia).
  assert (Hrs : sum_z (Znth i rows __default__List_Z) = sum).
  { rewrite <- (row_sum_prefix_full (Znth i rows __default__List_Z) grid_cols_pre) by lia.
    lia. }
Proof. Admitted.

Lemma proof_of_max_fill_entail_wit_7_split_goal_1 : max_fill_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_7_split_goal_2 : max_fill_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_7_split_goal_3 : max_fill_entail_wit_7_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_7 : max_fill_entail_wit_7.
Proof.
  pre_process_default; try entailer!.
  assert (Hi: i = grid_rows_pre) by lia.
  rewrite Hi in *.
  all: try match goal with
  | Hout : out = trips_prefix_z rows grid_rows_pre capacity_pre
    |- context[trips_prefix_z rows grid_rows_pre capacity_pre] =>
    rewrite <- Hout
  end.
  all: try match goal with
  | |- problem_115_spec_z rows capacity_pre out =>
    unfold problem_115_spec_z, problem_115_spec.
    pose proof (trips_prefix_z_to_required rows capacity_pre) as Hkey.
    { apply PreH13. apply PreH8. }
    rewrite Hkey.
    rewrite Z2Nat.inj_pos by assumption.
    reflexivity
  end.
  all: try lia.
Qed.
