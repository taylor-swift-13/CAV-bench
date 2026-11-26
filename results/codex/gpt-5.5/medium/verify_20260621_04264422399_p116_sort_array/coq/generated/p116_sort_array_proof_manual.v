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
From SimpleC.EE.CAV.verify_20260621_04264422399_p116_sort_array Require Import p116_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p116_sort_array.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_safety_wit_14 : p116_sort_array_safety_wit_14.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold bit_count_state_at_116, bit_count_state_116 in *;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end;
    pose proof (Z.rem_bound_pos n 2 ltac:(lia));
    lia.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 arr_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 arr_size_pre).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try exact H5; try exact H6.
    unfold sort_copy_prefix_116.
    simpl.
    repeat split; auto; lia.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Proof.
  pre_process.
  Exists (copied_l_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (copied_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (i + 1) arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
  - unfold sort_copy_prefix_116 in *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    split_pures; dump_pre_spatial; try lia; try exact H5; try exact H6.
    + exact H10.
    + repeat split; try lia.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil.
        lia.
      * rewrite H13.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_3 : p116_sort_array_entail_wit_3.
Proof.
  pre_process.
  unfold sort_copy_prefix_116 in H13.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hcopied : copied_l = input_l).
  {
    rewrite H15.
    rewrite sublist_self by lia.
    reflexivity.
  }
  subst copied_l.
  Exists nil.
  sep_apply (IntArray.seg_to_full data 0 (Zlength input_l) input_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval arr_size_pre).
  rewrite (IntArray.seg_empty retval 0 0).
  split_pure_spatial.
  - rewrite H8.
    replace (data + 0 * sizeof (INT)) with data by lia.
    replace (Zlength input_l - 0) with (Zlength input_l) by lia.
    cancel (IntArray.full data (Zlength input_l) input_l).
    cancel (IntArray.undef_seg retval 0 (Zlength input_l)).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> Zlength input_l).
    cancel (IntArray.full arr_pre (Zlength input_l) input_l).
  - split_pures; dump_pre_spatial; try lia; try exact H9; try exact H10.
    + exact H12.
    + unfold sort_score_prefix_116.
      simpl.
      repeat split; auto; try lia.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Proof.
  pre_process.
  Exists scores_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.seg bin 0 i scores_l_2).
    cancel (IntArray.undef_seg bin i arr_size_pre).
  - split_pures; dump_pre_spatial; try lia; try exact H10; try exact H11; try exact H12.
    pose proof (H11 i ltac:(lia)) as Hxi.
    unfold bit_count_state_at_116, bit_count_state_116.
    assert (Hret : retval = Znth i input_l 0).
    {
      rewrite H.
      unfold Zabs.
      rewrite Z.abs_eq by lia.
      reflexivity.
    }
    subst retval.
    rewrite Hret.
    split; [lia|].
    split; [lia|].
    split; [lia|].
    exists bit_fuel_116.
    split.
    + unfold bit_fuel_116; simpl; lia.
    + unfold bit_count_116; reflexivity.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_5 : p116_sort_array_entail_wit_5.
Proof.
  pre_process.
  Exists scores_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.seg bin 0 i scores_l_2).
    cancel (IntArray.undef_seg bin i arr_size_pre).
  - split_pures; dump_pre_spatial; try lia; try exact H9; try exact H10; try exact H11.
    unfold bit_count_state_at_116, bit_count_state_116 in *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    destruct H15 as [fuel [Hfuel Hloop]].
    destruct fuel as [|fuel'].
    { simpl in Hfuel; lia. }
    split; [lia|].
    split.
    { split.
      - apply Z.quot_pos; lia.
      - assert (n ÷ 2 <= n).
        { apply Z.quot_le_upper_bound; lia. }
        lia. }
    split.
    {
      pose proof (Z.rem_bound_pos n 2 ltac:(lia)).
      assert (Hloop_step :
        bit_count_loop_116 fuel' (n ÷ 2) (b + n % 2) =
        bit_count_116 (Znth i input_l 0)).
      {
        simpl in Hloop.
        destruct ((n <=? 0)%Z) eqn:Hle.
        - apply Z.leb_le in Hle; lia.
        - exact Hloop.
      }
      assert (Hlower : forall fuel n0 acc,
        0 <= n0 -> 0 <= acc -> acc <= bit_count_loop_116 fuel n0 acc).
      {
        intro fuel0; induction fuel0 as [|fuel0 IH]; intros n0 acc Hn0 Hacc; simpl; try lia.
        destruct ((n0 <=? 0)%Z) eqn:Hle; try lia.
        pose proof (Z.rem_bound_pos n0 2 ltac:(lia)).
        apply Z.leb_gt in Hle.
        specialize (IH (n0 ÷ 2) (acc + n0 % 2)).
        assert (0 <= n0 ÷ 2) by (apply Z.quot_pos; lia).
        lia.
      }
      assert (Hupper : forall fuel n0 acc,
        0 <= n0 -> 0 <= acc -> bit_count_loop_116 fuel n0 acc <= acc + Z.of_nat fuel).
      {
        intro fuel0; induction fuel0 as [|fuel0 IH]; intros n0 acc Hn0 Hacc; simpl; try lia.
        destruct ((n0 <=? 0)%Z) eqn:Hle; try lia.
        apply Z.leb_gt in Hle.
        pose proof (Z.rem_bound_pos n0 2 ltac:(lia)).
        specialize (IH (n0 ÷ 2) (acc + n0 % 2)).
        assert (0 <= n0 ÷ 2) by (apply Z.quot_pos; lia).
        assert (0 <= acc + n0 % 2) by lia.
        specialize (IH ltac:(lia) ltac:(lia)).
        lia.
      }
      pose proof (Hlower fuel' (n ÷ 2) (b + n % 2) ltac:(apply Z.quot_pos; lia) ltac:(lia)) as Hacc_lower.
      rewrite Hloop_step in Hacc_lower.
      assert (Hcount_upper : bit_count_116 (Znth i input_l 0) <= 31).
      {
        unfold bit_count_116, bit_fuel_116.
        specialize (Hupper 31%nat (Znth i input_l 0) 0 ltac:(lia) ltac:(lia)).
        simpl in Hupper.
        lia.
      }
      lia.
    }
    exists fuel'.
    split.
    + simpl in Hfuel.
      pose proof (Z.pow_pos_nonneg 2 (Z.of_nat fuel') ltac:(lia)).
      apply Z.quot_lt_upper_bound; lia.
    + simpl in Hloop.
      destruct (n <=? 0) eqn:Hle.
      * apply Z.leb_le in Hle; lia.
      * exact Hloop.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_6 : p116_sort_array_entail_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_7 : p116_sort_array_entail_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_8 : p116_sort_array_entail_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_9 : p116_sort_array_entail_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_1 : p116_sort_array_entail_wit_10_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_2 : p116_sort_array_entail_wit_10_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_3 : p116_sort_array_entail_wit_10_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_10_4 : p116_sort_array_entail_wit_10_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p116_sort_array_return_wit_1 : p116_sort_array_return_wit_1.
Proof.
  pre_process.
Qed.
