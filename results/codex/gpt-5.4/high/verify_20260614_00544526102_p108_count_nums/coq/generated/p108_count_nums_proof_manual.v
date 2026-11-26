Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260614_00544526102_p108_count_nums Require Import p108_count_nums_goal.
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
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold count_nums_prefix in H6.
    pose proof (proj2 H6) as Hcount.
    rewrite Hcount.
    unfold count_nums_impl.
    pose proof (filter_length_le (fun z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)) as Hflt.
    pose proof (proj1 (Nat2Z.inj_le _ _) Hflt) as HfltZ.
    assert (Hsublen : Z.of_nat (length (sublist 0 i input_l)) = i).
    { rewrite sublist_length; lia. }
    rewrite Hsublen in HfltZ.
    assert (Hcnt_le : Z.of_nat (length (filter (fun z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))) <= i).
    { exact HfltZ. }
    nia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold digit_scan_state in H9.
    destruct H9 as [_ [fuel [Hw_nonneg [Hw_bound [Hsum_nonneg [Hsumw _]]]]]].
    assert (0 <= w mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    assert (-10 < sum - w) by lia.
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold count_nums_prefix in H7.
    pose proof (proj2 H7) as Hcount.
    rewrite Hcount.
    unfold count_nums_impl.
    pose proof (filter_length_le (fun z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)) as Hflt.
    pose proof (proj1 (Nat2Z.inj_le _ _) Hflt) as HfltZ.
    assert (Hsublen : Z.of_nat (length (sublist 0 i input_l)) = i).
    { rewrite sublist_length; lia. }
    rewrite Hsublen in HfltZ.
    assert (Hcnt_le : Z.of_nat (length (filter (fun z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))) <= i).
    { exact HfltZ. }
    nia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold count_nums_prefix, count_nums_impl.
      split; [lia |].
      change (sublist 0 0 input_l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold digit_scan_state.
      exists 11%nat.
      split.
      { rewrite H. apply Z.abs_nonneg. }
      split.
      { rewrite H. rewrite H0. apply Z.abs_nonneg. }
      split.
      { rewrite H. rewrite H0. simpl. lia. }
      split.
      { lia. }
      split.
      { rewrite H. rewrite H0.
        unfold count_nums_int_range in H5.
        specialize (H5 i).
        assert (0 <= i < Zlength input_l) by lia.
        specialize (H5 H6).
        rewrite H in H5.
        rewrite H0 in H5.
        pose proof (Z.abs_nonneg (Znth i input_l 0)).
        lia. }
      { rewrite H. reflexivity. }
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      assert (0 <= w mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      lia.
    + dump_pre_spatial.
      unfold digit_scan_state in H8.
      destruct H8 as [Horig [fuel [Hw0 [Hwfuel [Hsum0 [Hsumw Heq]]]]]].
      destruct fuel as [|fuel'].
      { simpl in Hwfuel. lia. }
      exists fuel'.
      split; [exact Horig|].
      split.
      { split.
        - apply Z.div_pos; lia.
        - exact Hw0. }
      split.
      { apply Z.div_lt_upper_bound; try lia.
        replace (10 * 10 ^ Z.of_nat fuel') with (10 ^ Z.of_nat (S fuel')) by reflexivity.
        exact Hwfuel. }
      split.
      { assert (0 <= w mod 10 < 10) by (apply Z.mod_pos_bound; lia).
        lia. }
      split.
      { assert (Hwdecomp : w = (w / 10) * 10 + (w mod 10)) by (apply Z.div_mod_eq; lia).
        assert (0 <= w mod 10 < 10) by (apply Z.mod_pos_bound; lia).
        lia. }
      { simpl in Heq.
        rewrite Z.ltb_ge in Heq by lia.
        exact Heq. }
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_1 : p108_count_nums_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold count_nums_prefix in *.
      pose proof (proj2 H6) as Hcount.
      split; [lia |].
      rewrite Hcount.
      unfold count_nums_impl.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite filter_app.
      simpl.
      rewrite Z.gtb_lt by lia.
      simpl.
      rewrite Nat2Z.inj_succ.
      lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_2 : p108_count_nums_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold count_nums_prefix in *.
      pose proof (proj2 H7) as Hcount.
      split; [lia |].
      rewrite Hcount.
      unfold count_nums_impl.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite filter_app.
      simpl.
      assert (Hsum_digits : sum_digits (Znth i input_l 0) = sum - w).
      {
        unfold sum_digits.
        rewrite Z.gtb_ltb.
        destruct (Z.ltb_spec0 (Znth i input_l 0) 0).
        - unfold digit_scan_state in H9.
          destruct H9 as [_ [fuel [_ [_ [_ [_ Heq]]]]].
          destruct fuel.
          + simpl in Heq. exact Heq.
          + simpl in Heq.
            rewrite Z.ltb_lt in Heq by lia.
            exact Heq.
        - lia.
      }
      rewrite Hsum_digits.
      rewrite Z.gtb_lt by lia.
      simpl.
      rewrite Nat2Z.inj_succ.
      lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_3 : p108_count_nums_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold count_nums_prefix in *.
      pose proof (proj2 H7) as Hcount.
      split; [lia |].
      rewrite Hcount.
      unfold count_nums_impl.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite filter_app.
      simpl.
      assert (Hsum_digits : sum_digits (Znth i input_l 0) = sum - w).
      {
        unfold sum_digits.
        rewrite Z.gtb_ltb.
        destruct (Z.ltb_spec0 (Znth i input_l 0) 0).
        - unfold digit_scan_state in H9.
          destruct H9 as [_ [fuel [_ [_ [_ [_ Heq]]]]].
          destruct fuel.
          + simpl in Heq. exact Heq.
          + simpl in Heq.
            rewrite Z.ltb_lt in Heq by lia.
            exact Heq.
        - lia.
      }
      rewrite Hsum_digits.
      rewrite Z.gtb_ge by lia.
      simpl.
      lia.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold count_nums_prefix in H6.
    pose proof (proj2 H6) as Hcount.
    unfold problem_108_spec.
    replace i with n_size_pre in * by lia.
    rewrite H1 in Hcount.
    rewrite sublist_self in Hcount by reflexivity.
    exact Hcount.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold count_nums_int_range in H5.
  specialize (H5 i).
  assert (0 <= i < Zlength input_l) by lia.
  specialize (H5 H6).
  lia.
Qed.
