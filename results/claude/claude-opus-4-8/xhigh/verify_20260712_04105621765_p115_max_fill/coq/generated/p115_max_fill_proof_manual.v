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
From SimpleC.EE.CAV.verify_20260712_04105621765_p115_max_fill Require Import p115_max_fill_goal.
From SimpleC.EE.CAV.verify_20260712_04105621765_p115_max_fill Require Import p115_max_fill_proof_auto.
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
  all: try (unfold trips_prefix_z; simpl; reflexivity).
  all: try assumption.
Qed.

Lemma proof_of_max_fill_entail_wit_2_split_goal_1 : max_fill_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_2_split_goal_2 : max_fill_entail_wit_2_split_goal_2.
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
  replace (row_sum_prefix_z (Znth i rows nil) 0) with 0 by
    (unfold row_sum_prefix_z; simpl; reflexivity).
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
  assert (Hfss : forall (A:Type)(d:A)(n:nat)(l:list A),
    (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
  { intros A d n. induction n as [|n IHn]; intros l Hn;
    destruct l as [|x xs]; simpl in *; try lia; try reflexivity;
    rewrite (IHn xs) by lia; reflexivity. }
  assert (Hsapp : forall l1 l2, sum_z (l1 ++ l2) = sum_z l1 + sum_z l2)
    by (induction l1 as [|x xs IH]; intros l2; simpl; [lia | rewrite IH; lia]).
  assert (Hrspgen : forall (row: list Z) (jj: Z), 0 <= jj -> (Z.to_nat jj < length row)%nat ->
    row_sum_prefix_z row (jj+1) = row_sum_prefix_z row jj + Znth jj row 0).
  { intros row jj Hjj Hlt. unfold row_sum_prefix_z, Znth.
    replace (Z.to_nat (jj+1)) with (S (Z.to_nat jj)) by lia.
    rewrite (Hfss Z 0 (Z.to_nat jj) row Hlt). rewrite Hsapp. simpl. lia. }
  pose proof (Zlength_correct (Znth i rows nil)) as HC.
  pose proof (PreH20 i j ltac:(repeat split; lia)) as Hc0.
  rewrite (Znth_indep rows i __default__List_Z nil) in Hc0 by lia.
  Exists row_ptr_2.
  rewrite (Hrspgen (Znth i rows nil) j ltac:(lia) ltac:(lia)).
  entailer!.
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
  assert (Hj : j = grid_cols_pre) by lia. subst j.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    grid_pre i grid_rows_pre row_ptr rows
    (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (IntArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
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
  pre_process_default.
  assert (Hfss : forall (A:Type)(d:A)(n:nat)(l:list A),
    (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
  { intros A d n. induction n as [|n IHn]; intros l Hn;
    destruct l as [|x xs]; simpl in *; try lia; try reflexivity;
    rewrite (IHn xs) by lia; reflexivity. }
  assert (Htrip : trips_prefix_z rows (i+1) capacity_pre
                  = trips_prefix_z rows i capacity_pre + row_trip_z (Znth i rows nil) capacity_pre).
  { unfold trips_prefix_z, Znth.
    replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
    pose proof (Zlength_correct rows) as HCr.
    rewrite (Hfss (list Z) nil (Z.to_nat i) rows ltac:(lia)).
    rewrite map_app, fold_left_app. simpl. reflexivity. }
  assert (Hsum : sum = sum_z (Znth i rows nil)).
  { assert (He : Z.to_nat (Zlength (Znth i rows nil)) = length (Znth i rows nil))
      by (rewrite Zlength_correct, Nat2Z.id; reflexivity).
    rewrite PreH15. unfold row_sum_prefix_z. rewrite <- PreH16. rewrite He.
    rewrite firstn_all. reflexivity. }
  assert (Htv : row_trip_z (Znth i rows nil) capacity_pre = Z.quot (sum - 1) capacity_pre + 1).
  { unfold row_trip_z. rewrite <- Hsum.
    destruct (sum =? 0)%Z eqn:E; [apply Z.eqb_eq in E; lia | reflexivity]. }
  rewrite Htrip, Htv, <- PreH14.
  entailer!.
  all: try match goal with
  | |- context[Z.quot (?s - 1) ?cap] =>
      assert (0 <= Z.quot (s - 1) cap <= s - 1) by
        (split; [apply Z.quot_pos; lia | apply Z.quot_le_upper_bound; nia])
  end.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_1 : max_fill_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_2 : max_fill_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2_split_goal_3 : max_fill_entail_wit_6_2_split_goal_3.
Proof. Abort.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process_default.
  assert (Hfss : forall (A:Type)(d:A)(n:nat)(l:list A),
    (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
  { intros A d n. induction n as [|n IHn]; intros l Hn;
    destruct l as [|x xs]; simpl in *; try lia; try reflexivity;
    rewrite (IHn xs) by lia; reflexivity. }
  assert (Htrip : trips_prefix_z rows (i+1) capacity_pre
                  = trips_prefix_z rows i capacity_pre + row_trip_z (Znth i rows nil) capacity_pre).
  { unfold trips_prefix_z, Znth.
    replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
    pose proof (Zlength_correct rows) as HCr.
    rewrite (Hfss (list Z) nil (Z.to_nat i) rows ltac:(lia)).
    rewrite map_app, fold_left_app. simpl. reflexivity. }
  assert (Hsum : sum = sum_z (Znth i rows nil)).
  { assert (He : Z.to_nat (Zlength (Znth i rows nil)) = length (Znth i rows nil))
      by (rewrite Zlength_correct, Nat2Z.id; reflexivity).
    rewrite PreH15. unfold row_sum_prefix_z. rewrite <- PreH16. rewrite He.
    rewrite firstn_all. reflexivity. }
  assert (Htv0 : row_trip_z (Znth i rows nil) capacity_pre = 0).
  { unfold row_trip_z. rewrite <- Hsum.
    destruct (sum =? 0)%Z eqn:E; [reflexivity | apply Z.eqb_neq in E; lia]. }
  rewrite Htrip, Htv0, <- PreH14.
  entailer!.
  all: try lia; try nia.
Qed.

Lemma proof_of_max_fill_return_wit_1_split_goal_1 : max_fill_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process_default.
  entailer!.
  assert (AllF : forall (A:Type)(d:A)(P:A->Prop)(l:list A),
    (forall k, 0<=k<Zlength l -> P (Znth k l d)) -> Forall P l).
  { intros A d P l. induction l as [|a l IHl]; intros HH; [constructor|].
    constructor.
    - specialize (HH 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia));
      unfold Znth in HH; simpl in HH; exact HH.
    - apply IHl; intros k Hk; specialize (HH (k+1) ltac:(rewrite Zlength_cons; lia));
      unfold Znth in *; replace (Z.to_nat (k+1)) with (S (Z.to_nat k)) in HH by lia;
      simpl in HH; exact HH. }
  assert (sum_z_nonneg : forall row, Forall (fun x => 0<=x) row -> 0 <= sum_z row)
    by (intros row HF; induction HF; simpl; lia).
  assert (cw_gen : forall (row: list Z)(acc: nat), Forall (fun x=>0<=x) row ->
    Z.of_nat (fold_left Nat.add (map Z.to_nat row) acc) = Z.of_nat acc + sum_z row).
  { induction row as [|x xs IH]; intros acc HF; simpl; [lia|].
    inversion HF as [|? ? Hx Hxs]; subst; rewrite (IH (acc + Z.to_nat x)%nat Hxs);
    rewrite Nat2Z.inj_add, (Z2Nat.id x Hx); lia. }
  assert (cw_eq : forall row, Forall (fun x=>0<=x) row ->
    Z.of_nat (count_water (nat_row_of_z row)) = sum_z row).
  { intros row HF; unfold count_water, nat_row_of_z; rewrite (cw_gen row 0%nat HF); simpl; lia. }
  assert (row_trip_nonneg : forall row cap, 1<=cap -> Forall (fun x=>0<=x) row ->
    0 <= row_trip_z row cap).
  { intros row cap Hc HF; unfold row_trip_z; destruct (sum_z row =? 0)%Z eqn:E; [lia|].
    apply Z.eqb_neq in E; pose proof (sum_z_nonneg row HF);
    assert (0 <= Z.quot (sum_z row - 1) cap) by (apply Z.quot_pos; lia); lia. }
  assert (trip_to_nat : forall row cap, 1<=cap -> Forall (fun x=>0<=x) row ->
    Z.to_nat (row_trip_z row cap)
    = ((count_water (nat_row_of_z row) + Z.to_nat cap - 1)/Z.to_nat cap)%nat).
  { intros row cap Hc HF. pose proof (cw_eq row HF) as Hcw. pose proof (sum_z_nonneg row HF) as Hs.
    set (s := sum_z row) in *. set (cn := Z.to_nat cap).
    assert (Hcn : (1<=cn)%nat) by (unfold cn; lia).
    assert (Hw : count_water (nat_row_of_z row) = Z.to_nat s)
      by (apply Nat2Z.inj; rewrite Hcw, Z2Nat.id by lia; reflexivity).
    rewrite Hw; unfold row_trip_z; fold s; destruct (s =? 0)%Z eqn:E.
    - apply Z.eqb_eq in E; rewrite E; change (Z.to_nat 0) with 0%nat; symmetry;
      replace (0+cn-1)%nat with (cn-1)%nat by lia; apply Nat.div_small; lia.
    - apply Z.eqb_neq in E; assert (Hspos : 0 < s) by lia;
      assert (Hq0 : 0 <= Z.quot (s-1) cap) by (apply Z.quot_pos; lia);
      rewrite Z2Nat.inj_add by lia;
      rewrite (Z.quot_div_nonneg (s-1) cap ltac:(lia) ltac:(lia));
      rewrite (Z2Nat.inj_div (s-1) cap ltac:(lia) ltac:(lia));
      replace (Z.to_nat (s-1)) with (Z.to_nat s - 1)%nat by (rewrite Z2Nat.inj_sub by lia; simpl; reflexivity);
      change (Z.to_nat 1) with 1%nat; change (Z.to_nat cap) with cn;
      replace (Z.to_nat s + cn - 1)%nat with ((Z.to_nat s - 1) + 1*cn)%nat by lia;
      rewrite Nat.div_add by lia; reflexivity. }
  assert (Hgen : forall (cap:Z), 1<=cap -> forall (rs: list (list Z))(a:Z), 0<=a ->
    Forall (fun row => Forall (fun x=>0<=x) row) rs ->
    Z.to_nat (fold_left Z.add (map (fun row => row_trip_z row cap) rs) a)
    = fold_left (fun acc well => (acc + (count_water well + Z.to_nat cap - 1)/Z.to_nat cap)%nat)
        (map nat_row_of_z rs) (Z.to_nat a)).
  { intros cap Hc rs. induction rs as [|row rest IHrs]; intros a Ha HF; simpl; [reflexivity|].
    inversion HF as [|? ? Hrow Hrest]; subst.
    assert (Hrtn : 0 <= row_trip_z row cap) by (apply row_trip_nonneg; assumption).
    rewrite (IHrs (a + row_trip_z row cap) ltac:(lia) Hrest); f_equal;
    rewrite Z2Nat.inj_add by assumption; rewrite (trip_to_nat row cap Hc Hrow); reflexivity. }
  assert (Hi : i = Zlength rows) by lia.
  rewrite PreH15, Hi.
  unfold problem_115_spec_z, problem_115_spec.
  unfold trips_prefix_z.
  assert (He : Z.to_nat (Zlength rows) = length rows) by (rewrite Zlength_correct, Nat2Z.id; reflexivity).
  rewrite He, firstn_all.
  assert (HFrows : Forall (fun row => Forall (fun x=>0<=x) row) rows).
  { apply (AllF (list Z) __default__List_Z). intros k Hk.
    apply (AllF Z 0). intros c Hc2.
    assert (Hlk : Zlength (Znth k rows __default__List_Z) = grid_cols_pre) by (apply PreH11; lia).
    rewrite Hlk in Hc2.
    pose proof (PreH12 k c ltac:(repeat split; lia)); lia. }
  rewrite (Hgen capacity_pre ltac:(lia) rows 0 ltac:(lia) HFrows).
  unfold required_trips_impl, nat_grid_of_z.
  simpl (Z.to_nat 0). reflexivity.
Qed.
