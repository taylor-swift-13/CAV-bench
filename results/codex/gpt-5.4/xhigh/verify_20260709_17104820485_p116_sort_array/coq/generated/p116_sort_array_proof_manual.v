Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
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
From SimpleC.EE.CAV.verify_20260709_17104820485_p116_sort_array Require Import p116_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p116_sort_array.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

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
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    lazymatch goal with
    | Hbc: bit_count_state_at_116 _ _ _ _ |- _ =>
        unfold bit_count_state_at_116, bit_count_state_116 in Hbc;
        destruct Hbc as (_ & Hn & Hb & _);
        destruct Hn as [Hn0 Hnmax];
        destruct Hb as [Hb0 Hb31];
        pose proof (Zrem_lt_pos n 2) as Hrem;
        specialize (Hrem (ltac:(lia)) (ltac:(lia)));
        lia
    end.
  - dump_pre_spatial.
    lazymatch goal with
    | Hbc: bit_count_state_at_116 _ _ _ _ |- _ =>
        unfold bit_count_state_at_116, bit_count_state_116 in Hbc;
        destruct Hbc as (_ & Hn & Hb & _);
        destruct Hn as [Hn0 Hnmax];
        destruct Hb as [Hb0 Hb31];
        pose proof (Zrem_lt_pos n 2) as Hrem;
        specialize (Hrem (ltac:(lia)) (ltac:(lia)));
        lia
    end.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_11 : p116_sort_array_entail_wit_11.
Proof.
  pre_process.
  assert (Hi : score_i = arr_size_pre) by lia.
  subst score_i.
  Exists score_l_2.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    cancel (IntArray.full bin arr_size_pre score_l_2).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> arr_size_pre).
    cancel.
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_12 : p116_sort_array_entail_wit_12.
Proof.
  pre_process.
  Exists input_l.
  Exists score_l_2.
  split_pure_spatial.
  - cancel (IntArray.full bin arr_size_pre score_l_2).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> arr_size_pre).
  - split_pures.
    + dump_pre_spatial.
      lazymatch goal with
      | Hout: out <> 0 |- _ => exact Hout
      end.
    + dump_pre_spatial.
      lazymatch goal with
      | Hdata: data <> 0 |- _ => exact Hdata
      end.
    + dump_pre_spatial.
      lazymatch goal with
      | Hbin: bin <> 0 |- _ => exact Hbin
      end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lazymatch goal with
      | Hlt: arr_size_pre < INT_MAX |- _ => exact Hlt
      end.
    + dump_pre_spatial.
      lazymatch goal with
      | Heq: arr_size_pre = Zlength input_l |- _ => exact Heq
      end.
    + dump_pre_spatial.
      lazymatch goal with
      | Hrange: sort_array_116_int_range input_l |- _ => exact Hrange
      end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hlen : arr_size_pre = Zlength input_l) by auto.
      assert (Hscore : sort_score_prefix_116 arr_size_pre input_l score_l_2) by auto.
      unfold sort_outer_state_116, sort_score_prefix_116 in *.
      destruct Hscore as ((Hle0 & Hlei) & Hrest).
      destruct Hrest as [Hlen_score Hscore_eq].
      split; [lia |].
      split; [reflexivity |].
      split; [rewrite Hlen_score; exact Hlen |].
      split; [unfold bubble_outer_prefix_116; simpl; reflexivity |].
      rewrite (sublist_self input_l arr_size_pre) in Hscore_eq by exact Hlen.
      simpl in Hscore_eq.
      exact Hscore_eq.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_13 : p116_sort_array_entail_wit_13.
Proof.
  pre_process.
  Exists output_l_2.
  Exists score_l_2.
  split_pure_spatial.
  - cancel (IntArray.full bin arr_size_pre score_l_2).
    cancel (IntArray.full data arr_size_pre output_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> arr_size_pre).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      lazymatch goal with
      | Houter: sort_outer_state_116 outer_i input_l output_l_2 score_l_2 |- _ =>
          unfold sort_inner_state_116, sort_outer_state_116 in *;
          destruct Houter as (Hi & Hlen_out & Hlen_score & Hout & Hscore);
          repeat split;
          try lia;
          try exact Hlen_out;
          try exact Hlen_score;
          try exact Hscore;
          simpl;
          exact Hout
      end.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_16 : p116_sort_array_entail_wit_16.
Proof.
  pre_process.
  assert (Hi : outer_i = arr_size_pre) by lia.
  subst outer_i.
  Exists output_l_2.
  Exists score_l_2.
  split_pure_spatial.
  - cancel (IntArray.full bin arr_size_pre score_l_2).
    cancel (IntArray.full data arr_size_pre output_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> arr_size_pre).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p116_sort_array_partial_solve_wit_7_pure : p116_sort_array_partial_solve_wit_7_pure.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    lazymatch goal with
    | Hrange: sort_array_116_int_range input_l |- _ =>
        specialize (Hrange score_i ltac:(lia));
        lia
    end.
  - dump_pre_spatial.
    lazymatch goal with
    | Hrange: sort_array_116_int_range input_l |- _ =>
        specialize (Hrange score_i ltac:(lia));
        lia
    end.
Qed.

Lemma proof_of_p116_sort_array_partial_solve_wit_31_pure : p116_sort_array_partial_solve_wit_31_pure.
Proof.
  pre_process.
  repeat apply _derivable1_andp_intros.
  - dump_pre_spatial.
    lazymatch goal with
    | Hbin: bin <> 0 |- _ => exact Hbin
    end.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    lazymatch goal with
    | Houter: sort_outer_state_116 arr_size_pre input_l output_l score_l |- _ =>
        unfold sort_outer_state_116 in Houter;
        destruct Houter as (_ & _ & Hlen_score & _ & _);
        lia
    end.
Qed.

Lemma proof_of_p116_sort_array_return_wit_1 : p116_sort_array_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2.
  Exists arr_size_pre.
  Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 arr_size_pre output_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> arr_size_pre).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      lazymatch goal with
      | Houter: sort_outer_state_116 arr_size_pre input_l output_l_2 score_l |- _ =>
          unfold sort_outer_state_116 in Houter;
          destruct Houter as (_ & Hlen_out & _ & _ & _);
          lia
      end.
    + dump_pre_spatial.
      assert (Houter : sort_outer_state_116 arr_size_pre input_l output_l_2 score_l) by auto.
      unfold problem_116_spec.
      unfold sort_outer_state_116 in Houter.
      destruct Houter as (_ & _ & _ & Hout_eq & _).
      rewrite Hout_eq.
      unfold bubble_outer_prefix_116, bubble_sort_116.
      rewrite H4.
      rewrite Zlength_correct.
      rewrite Nat2Z.id.
      reflexivity.
Qed.
