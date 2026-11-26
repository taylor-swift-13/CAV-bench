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
From SimpleC.EE.CAV.verify_20260625_09144815167_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
    unfold count_nums_impl in *.
    assert (Hnn : 0 <= num) by (rewrite Hnum; lia).
    assert (Hf : (length (filter (fun z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)) <= length (sublist 0 i input_l))%nat) by apply filter_length_le.
    assert (Hzl : Zlength (sublist 0 i input_l) = i) by (apply Zlength_sublist0; lia).
    rewrite (Zlength_correct (sublist 0 i input_l)) in Hzl.
    assert (Hnl : num <= i).
    { rewrite Hnum. apply Z.le_trans with (m := Z.of_nat (length (sublist 0 i input_l))).
      + apply Nat2Z.inj_le. exact Hf.
      + lia. }
    lia.
  - dump_pre_spatial.
    match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
    unfold count_nums_impl in *.
    assert (Hnn : 0 <= num) by (rewrite Hnum; lia).
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    unfold digit_scan_state in *.
    destruct H8 as [Horig [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]].
    assert (Hmod : 0 <= w mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    destruct Hmod as [Hmod1 Hmod2].
    lia.
  - dump_pre_spatial.
    unfold digit_scan_state in *.
    destruct H8 as [Horig [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]].
    assert (Hmod : 0 <= w mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    destruct Hmod as [Hmod1 Hmod2].
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    unfold digit_scan_state in *.
    destruct H8 as [Horig [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]].
    lia.
  - dump_pre_spatial.
    unfold digit_scan_state in *.
    destruct H8 as [Horig [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]].
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
    unfold count_nums_impl in *.
    assert (Hnn : 0 <= num) by (rewrite Hnum; lia).
    assert (Hf : (length (filter (fun z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l)) <= length (sublist 0 i input_l))%nat) by apply filter_length_le.
    assert (Hzl : Zlength (sublist 0 i input_l) = i) by (apply Zlength_sublist0; lia).
    rewrite (Zlength_correct (sublist 0 i input_l)) in Hzl.
    assert (Hnl : num <= i).
    { rewrite Hnum. apply Z.le_trans with (m := Z.of_nat (length (sublist 0 i input_l))).
      + apply Nat2Z.inj_le. exact Hf.
      + lia. }
    lia.
  - dump_pre_spatial.
    match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
    unfold count_nums_impl in *.
    assert (Hnn : 0 <= num) by (rewrite Hnum; lia).
    lia.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial.
    match goal with H : count_nums_int_range _ |- _ => assert (Hidx : 0 <= i < Zlength input_l) by lia; unfold count_nums_int_range in H; specialize (H i Hidx) end.
    lia.
  - dump_pre_spatial.
    match goal with H : count_nums_int_range _ |- _ => assert (Hidx : 0 <= i < Zlength input_l) by lia; unfold count_nums_int_range in H; specialize (H i Hidx) end.
    lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + match goal with H : n_size_pre = Zlength input_l |- _ => exact H end.
    + match goal with H : n_size_pre < _ |- _ => exact H end.
    + match goal with H : count_nums_int_range _ |- _ => exact H end.
    + lia.
    + lia.
    + unfold count_nums_prefix, count_nums_impl. split; [lia|].
      assert (Hzl : Zlength (sublist 0 0 input_l) = 0) by (apply Zlength_sublist0; assert (0 <= Zlength input_l) by (rewrite Zlength_correct; lia); lia).
      rewrite <- Zlength_correct in Hzl.
      assert (Hf : (length (filter (fun z => Z.gtb (sum_digits z) 0) (sublist 0 0 input_l)) <= length (sublist 0 0 input_l))%nat) by apply filter_length_le.
      assert (Z.of_nat (length (filter (fun z => Z.gtb (sum_digits z) 0) (sublist 0 0 input_l))) <= 0).
      { apply Z.le_trans with (m := Z.of_nat (length (sublist 0 0 input_l))).
        + apply Nat2Z.inj_le. exact Hf.
        + exact Hzl. }
      lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  Exists (Zabs (Znth i input_l 0)).
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + match goal with H : n_size_pre = Zlength input_l |- _ => exact H end.
    + match goal with H : n_size_pre < _ |- _ => exact H end.
    + match goal with H : count_nums_int_range _ |- _ => exact H end.
    + match goal with H : 0 <= i |- _ => exact H end.
    + match goal with H : i < n_size_pre |- _ => exact H end.
    + match goal with H : count_nums_prefix _ _ _ |- _ => exact H end.
    + match goal with H : Znth i input_l 0 <= 0 |- _ => exact H end.
    + reflexivity.
    + match goal with H : retval = Zabs (Znth i input_l 0) |- _ => rewrite <- H end.
      unfold digit_scan_state. split.
      * match goal with H : count_nums_int_range _ |- _ => unfold count_nums_int_range in H; assert (Hidx : 0 <= i < Zlength input_l) by lia; specialize (H i Hidx) end.
        assert (0 <= Zabs (Znth i input_l 0)) by apply Z.abs_nonneg. lia.
      * exists 11. split.
        * apply Z.abs_nonneg.
        * split.
          * match goal with H : count_nums_int_range _ |- _ => unfold count_nums_int_range in H; assert (Hidx : 0 <= i < Zlength input_l) by lia; specialize (H i Hidx) end.
            assert (0 <= Zabs (Znth i input_l 0)) by apply Z.abs_nonneg. lia.
          * split. lia.
            split.
            * match goal with H : count_nums_int_range _ |- _ => unfold count_nums_int_range in H; assert (Hidx : 0 <= i < Zlength input_l) by lia; specialize (H i Hidx) end.
              assert (0 <= Zabs (Znth i input_l 0)) by apply Z.abs_nonneg. lia.
            * reflexivity.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  Exists original_2.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + match goal with H : n_size_pre = Zlength input_l |- _ => exact H end.
    + match goal with H : n_size_pre < _ |- _ => exact H end.
    + match goal with H : count_nums_int_range _ |- _ => exact H end.
    + match goal with H : 0 <= i |- _ => exact H end.
    + match goal with H : i < n_size_pre |- _ => exact H end.
    + match goal with H : count_nums_prefix _ _ _ |- _ => exact H end.
    + match goal with H : Znth i input_l 0 <= 0 |- _ => exact H end.
    + reflexivity.
    + match goal with H : digit_scan_state _ _ _ |- _ => unfold digit_scan_state in H; destruct H as [Horig [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]] end.
      split.
      * exact Horig.
      * destruct fuel as [|[|fuel']].
        -- exfalso. assert (10 ^ Z.of_nat 0 = 1) by reflexivity. lia.
        -- exfalso. assert (10 ^ Z.of_nat 1 = 10) by reflexivity. lia.
        -- exists (S fuel'). split.
           * assert (0 <= w ÷ 10) by lia. lia.
           * split.
             * assert (Hpow : 10 ^ Z.of_nat (S (S fuel')) = 10 * 10 ^ Z.of_nat (S fuel')).
               { rewrite Z.pow_succ_r. lia. }
               rewrite Hpow in Hw2.
               assert (10 * (w ÷ 10) <= w) by (apply Z.div_mul_le; lia).
               lia.
             * split.
               * assert (0 <= w mod 10) by lia. lia.
               * split.
                 * assert (0 <= w mod 10) by lia.
                   assert (w mod 10 + w ÷ 10 <= w) by lia. lia.
                 * simpl. rewrite Z.abs_neq. lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_1 : p108_count_nums_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + match goal with H : n_size_pre = Zlength input_l |- _ => exact H end.
    + match goal with H : n_size_pre < _ |- _ => exact H end.
    + match goal with H : count_nums_int_range _ |- _ => exact H end.
    + lia.
    + lia.
    + unfold count_nums_prefix, count_nums_impl in *.
      match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
      split.
      * lia.
      * assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ sublist i (i + 1) input_l).
        { apply sublist_split. lia. lia. }
        assert (Hsing : sublist i (i + 1) input_l = Znth i input_l 0 :: nil).
        { apply sublist_single. lia. }
        rewrite Hsub, Hsing, filter_app, Hnum.
        simpl.
        assert (Hsd : sum_digits (Znth i input_l 0) = 1).
        { unfold sum_digits. destruct (Znth i input_l 0 >? 0) eqn:E.
          - reflexivity.
          - assert (Znth i input_l 0 <= 0) by lia. lia. }
        rewrite Hsd. simpl. lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_2 : p108_count_nums_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + match goal with H : n_size_pre = Zlength input_l |- _ => exact H end.
    + match goal with H : n_size_pre < _ |- _ => exact H end.
    + match goal with H : count_nums_int_range _ |- _ => exact H end.
    + lia.
    + lia.
    + unfold count_nums_prefix, count_nums_impl in *.
      match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
      split.
      * lia.
      * assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ sublist i (i + 1) input_l).
        { apply sublist_split. lia. lia. }
        assert (Hsing : sublist i (i + 1) input_l = Znth i input_l 0 :: nil).
        { apply sublist_single. lia. }
        rewrite Hsub, Hsing, filter_app, Hnum.
        simpl.
        assert (Hsd : sum_digits (Znth i input_l 0) = signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0).
        { unfold sum_digits. destruct (Znth i input_l 0 >? 0) eqn:E.
          - assert (Znth i input_l 0 > 0) by lia. lia.
          - reflexivity. }
        rewrite Hsd.
        match goal with H : digit_scan_state _ _ _ |- _ => unfold digit_scan_state in H; destruct H as [_ [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]] end.
        assert (Hwlt : w < 10) by (match goal with H : w < 10 |- _ => exact H end).
        assert (Hsdl_eq : signed_digit_loop fuel w sum = sum - w).
        { destruct fuel.
          - reflexivity.
          - simpl. assert (w <? 10 = true) by lia. rewrite H. reflexivity. }
        rewrite Hsdl_eq in Hsdl.
        rewrite Hsdl in Hsd.
        match goal with H : sum - w > 0 |- _ => assert (signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0 > 0) by lia end.
        unfold sum_digits in Hsd.
        destruct (Znth i input_l 0 >? 0) eqn:E2.
        - assert (Znth i input_l 0 > 0) by lia. lia.
        - simpl. lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_3 : p108_count_nums_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + match goal with H : n_size_pre = Zlength input_l |- _ => exact H end.
    + match goal with H : n_size_pre < _ |- _ => exact H end.
    + match goal with H : count_nums_int_range _ |- _ => exact H end.
    + lia.
    + lia.
    + unfold count_nums_prefix, count_nums_impl in *.
      match goal with H : count_nums_prefix _ _ _ |- _ => destruct H as [Hrange Hnum] end.
      split.
      * lia.
      * assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ sublist i (i + 1) input_l).
        { apply sublist_split. lia. lia. }
        assert (Hsing : sublist i (i + 1) input_l = Znth i input_l 0 :: nil).
        { apply sublist_single. lia. }
        rewrite Hsub, Hsing, filter_app, Hnum.
        simpl.
        assert (Hsd : sum_digits (Znth i input_l 0) = signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0).
        { unfold sum_digits. destruct (Znth i input_l 0 >? 0) eqn:E.
          - assert (Znth i input_l 0 > 0) by lia. lia.
          - reflexivity. }
        rewrite Hsd.
        match goal with H : digit_scan_state _ _ _ |- _ => unfold digit_scan_state in H; destruct H as [_ [fuel [Hw1 [Hw2 [Hsum [Hbound Hsdl]]]]]] end.
        assert (Hwlt : w < 10) by (match goal with H : w < 10 |- _ => exact H end).
        assert (Hsdl_eq : signed_digit_loop fuel w sum = sum - w).
        { destruct fuel.
          - reflexivity.
          - simpl. assert (w <? 10 = true) by lia. rewrite H. reflexivity. }
        rewrite Hsdl_eq in Hsdl.
        rewrite Hsdl in Hsd.
        match goal with H : sum - w <= 0 |- _ => assert (signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0 <= 0) by lia end.
        unfold sum_digits in Hsd.
        destruct (Znth i input_l 0 >? 0) eqn:E2.
        - assert (Znth i input_l 0 > 0) by lia. lia.
        - simpl. lia.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + unfold problem_108_spec.
      match goal with H : count_nums_prefix _ _ _ |- _ => unfold count_nums_prefix in H; destruct H as [Hrange Hnum] end.
      rewrite <- Hnum.
      assert (Hsub : sublist 0 n_size_pre input_l = input_l).
      { apply sublist_self. match goal with H : n_size_pre = Zlength input_l |- _ => exact H end. }
      rewrite Hsub. reflexivity.
Qed.
