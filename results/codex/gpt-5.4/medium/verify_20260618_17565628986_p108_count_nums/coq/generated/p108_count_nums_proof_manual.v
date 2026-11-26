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
From SimpleC.EE.CAV.verify_20260618_17565628986_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_eq.
    lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_neq.
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  dump_pre_spatial.
  match goal with
  | Hprefix: count_nums_prefix _ _ _ |- _ =>
      unfold count_nums_prefix in Hprefix;
      destruct Hprefix as [_ Hnum]
  end.
  subst num.
  unfold count_nums_impl.
  assert (Hfilter_le:
            (Datatypes.length
               (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)) <=
             Datatypes.length (sublist 0 i input_l))%nat).
  {
    induction (sublist 0 i input_l); simpl; try lia.
    destruct (Z.gtb (sum_digits a) 0); simpl; lia.
  }
  assert (Hsub_len_nat: Datatypes.length (sublist 0 i input_l) = Z.to_nat i).
  { rewrite sublist_length; lia. }
  assert (Hsub_len: Z.of_nat (Datatypes.length (sublist 0 i input_l)) = i).
  { rewrite Hsub_len_nat. rewrite Z2Nat.id by lia. reflexivity. }
  apply Nat2Z.inj_le in Hfilter_le.
  rewrite Hsub_len in Hfilter_le.
  remember (Z.of_nat (Datatypes.length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)))) as cnt.
  assert (Hcnt_le: cnt <= i).
  { subst cnt. exact Hfilter_le. }
  assert (Hupper: cnt + 1 <= INT_MAX).
  {
    assert (Hi_bound: i + 1 <= INT_MAX).
    {
      match goal with
      | Hlt_i: i < ?n, Hlt_n: ?n < INT_MAX |- _ => lia
      end.
    }
    eapply Z.le_trans.
    - apply Z.add_le_mono_r.
      exact Hcnt_le.
    - exact Hi_bound.
  }
  split.
  - subst cnt. exact Hupper.
  - lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  dump_pre_spatial.
  match goal with
  | Hstate: digit_scan_state _ _ _ |- _ =>
      unfold digit_scan_state in Hstate;
      destruct Hstate as [[_ _] [fuel [Hcur [Hfuel [Hsum_nonneg [Hsum_bound _]]]]]]
  end.
  assert (0 <= w mod 10 < 10) by (apply Z.rem_bound_pos; lia).
  lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  match goal with
  | Hstate: digit_scan_state _ _ _ |- _ =>
      unfold digit_scan_state in Hstate;
      destruct Hstate as [[_ _] [_ [_ [_ [Hsum_nonneg [Hsum_bound _]]]]]]
  end.
  lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | Hprefix: count_nums_prefix _ _ _ |- _ =>
      unfold count_nums_prefix in Hprefix;
      destruct Hprefix as [_ Hnum]
  end.
  subst num.
  unfold count_nums_impl.
  assert (Hfilter_le:
            (Datatypes.length
               (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)) <=
             Datatypes.length (sublist 0 i input_l))%nat).
  {
    induction (sublist 0 i input_l); simpl; try lia.
    destruct (Z.gtb (sum_digits a) 0); simpl; lia.
  }
  assert (Hsub_len_nat: Datatypes.length (sublist 0 i input_l) = Z.to_nat i).
  { rewrite sublist_length; lia. }
  assert (Hsub_len: Z.of_nat (Datatypes.length (sublist 0 i input_l)) = i).
  { rewrite Hsub_len_nat. rewrite Z2Nat.id by lia. reflexivity. }
  apply Nat2Z.inj_le in Hfilter_le.
  rewrite Hsub_len in Hfilter_le.
  remember (Z.of_nat (Datatypes.length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)))) as cnt.
  assert (Hcnt_le: cnt <= i).
  { subst cnt. exact Hfilter_le. }
  assert (Hupper: cnt + 1 <= INT_MAX).
  {
    assert (Hi_bound: i + 1 <= INT_MAX).
    {
      match goal with
      | Hlt_i: i < ?n, Hlt_n: ?n < INT_MAX |- _ => lia
      end.
    }
    eapply Z.le_trans.
    - apply Z.add_le_mono_r.
      exact Hcnt_le.
    - exact Hi_bound.
  }
  split.
  - subst cnt. exact Hupper.
  - lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    assert (Hprefix0: count_nums_prefix 0 input_l 0).
    {
      unfold count_nums_prefix, count_nums_impl.
      split; [lia |].
      change (sublist 0 0 input_l) with (@nil Z).
      reflexivity.
    }
    repeat split; try lia; try assumption.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    match goal with
    | Hrange: count_nums_int_range input_l |- _ =>
        pose proof (Hrange i) as Hzi
    end.
    assert (INT_MIN < Znth i input_l 0 <= INT_MAX) by (apply Hzi; lia).
    unfold digit_scan_state.
    repeat split; try lia; try assumption.
    exists 11%nat.
    split; [lia |].
    split.
    + assert (10 ^ Z.of_nat 11 > INT_MAX) by vm_compute; lia.
    + split.
      * lia.
      * split.
        { rewrite H. lia. }
        { rewrite H. reflexivity. }
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold digit_scan_state in H10.
    destruct H10 as [[Horig_nonneg Horig_bound] [fuel [Hcur_range [Hcur_lt [Hsum_nonneg [Hsum_bound Hscan]]]]]].
    destruct fuel as [|fuel'].
    { simpl in Hcur_lt. lia. }
    unfold digit_scan_state.
    repeat split; try lia; try assumption.
    exists fuel'.
    split.
    + split.
      * assert (0 <= w mod 10 < 10) by (apply Z.rem_bound_pos; lia).
        split.
        { apply Z.quot_pos; lia. }
        { lia. }
      * assert (Hwq: w = 10 * (w ÷ 10) + w mod 10) by (apply Z.quot_rem; lia).
        assert (Hrem: 0 <= w mod 10 < 10) by (apply Z.rem_bound_pos; lia).
        replace (10 ^ Z.of_nat (S fuel')) with (10 * 10 ^ Z.of_nat fuel') in Hcur_lt by (simpl; lia).
        lia.
    + split.
      * assert (0 <= w mod 10 < 10) by (apply Z.rem_bound_pos; lia).
        lia.
      * split.
        { assert (Hwq: w = 10 * (w ÷ 10) + w mod 10) by (apply Z.quot_rem; lia).
          assert (Hrem: 0 <= w mod 10 < 10) by (apply Z.rem_bound_pos; lia).
          lia. }
        { simpl in Hscan.
          rewrite Z.ltb_ge in Hscan by lia.
          exact Hscan. }
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_1 : p108_count_nums_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    match goal with
    | Hprefix: count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [_ Hnum]
    end.
    assert (Hnext: count_nums_prefix (i + 1) input_l (num + 1)).
    {
      unfold count_nums_prefix.
      split; [lia |].
      subst num.
      unfold count_nums_impl.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite filter_app.
      unfold sum_digits.
      rewrite Z.gtb_lt by lia.
      simpl.
      lia.
    }
    repeat split; try lia; try assumption.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_2 : p108_count_nums_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold digit_scan_state in H11.
    destruct H11 as [[_ _] [fuel [_ [_ [_ [_ Hscan]]]]]].
    assert (Hdigit: sum_digits (Znth i input_l 0) = sum - w).
    {
      unfold sum_digits.
      rewrite Z.gtb_ge by lia.
      destruct fuel; simpl in Hscan.
      - exact (eq_sym Hscan).
      - rewrite Z.ltb_lt in Hscan by lia.
        exact (eq_sym Hscan).
    }
    match goal with
    | Hprefix: count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [_ Hnum]
    end.
    assert (Hnext: count_nums_prefix (i + 1) input_l (num + 1)).
    {
      unfold count_nums_prefix.
      split; [lia |].
      subst num.
      unfold count_nums_impl.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite filter_app.
      rewrite Hdigit.
      rewrite Z.gtb_lt by lia.
      simpl.
      lia.
    }
    repeat split; try lia; try assumption.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_3 : p108_count_nums_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold digit_scan_state in H11.
    destruct H11 as [[_ _] [fuel [_ [_ [_ [_ Hscan]]]]]].
    assert (Hdigit: sum_digits (Znth i input_l 0) = sum - w).
    {
      unfold sum_digits.
      rewrite Z.gtb_ge by lia.
      destruct fuel; simpl in Hscan.
      - exact (eq_sym Hscan).
      - rewrite Z.ltb_lt in Hscan by lia.
        exact (eq_sym Hscan).
    }
    match goal with
    | Hprefix: count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [_ Hnum]
    end.
    assert (Hnext: count_nums_prefix (i + 1) input_l num).
    {
      unfold count_nums_prefix.
      split; [lia |].
      unfold count_nums_impl in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite filter_app.
      rewrite Hdigit.
      rewrite Z.gtb_ge by lia.
      simpl.
      exact Hnum.
    }
    repeat split; try lia; try assumption.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold count_nums_prefix in H7.
    destruct H7 as [_ Hnum].
    unfold problem_108_spec.
    assert (Hi: i = n_size_pre) by lia.
    subst i.
    rewrite (sublist_self input_l n_size_pre) in Hnum by lia.
    exact Hnum.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  match goal with
  | Hrange: count_nums_int_range input_l |- _ =>
      pose proof (Hrange i) as Hzi
  end.
  assert (INT_MIN < Znth i input_l 0 <= INT_MAX) by (apply Hzi; lia).
  lia.
Qed.
