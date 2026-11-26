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
From SimpleC.EE.CAV.proof_20260625_08440126229_p116_sort_array Require Import p116_sort_array_goal.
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
  assert (Hmod : 0 <= n % 2 < 2) by (apply Z.rem_bound_pos; lia).
  entailer!.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 arr_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 arr_size_pre).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - entailer!.
    unfold sort_copy_prefix_116.
    simpl.
    repeat split; auto; try lia.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  Exists (output_l_2 ++ Znth i input_l 0 :: nil).
  match goal with
  | Hcopy : sort_copy_prefix_116 i input_l output_l_2 |- _ =>
      unfold sort_copy_prefix_116 in Hcopy;
      destruct Hcopy as [Hcopy_lo [Hcopy_len Hcopy_eq]]
  end.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.seg data 0 (i + 1) (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (i + 1) arr_size_pre).
  - split_pures; try lia.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
    unfold sort_copy_prefix_116.
    split; [lia|].
    split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil, Hcopy_len.
      lia.
    + rewrite Hcopy_eq.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  match goal with
  | Hcopy : sort_copy_prefix_116 arr_size_pre input_l output_l |- _ =>
      unfold sort_copy_prefix_116 in Hcopy;
      destruct Hcopy as [_ [Hcopy_len Hcopy_eq]]
  end.
  assert (Hself : sublist 0 arr_size_pre input_l = input_l) by (apply sublist_self; lia).
  rewrite Hcopy_eq in Hself.
  subst output_l.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data 0 arr_size_pre input_l).
  split_pure_spatial.
  - cancel ((( &( "i" ) )) # Int  |-> arr_size_pre).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
  - split_pures; auto.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_5 : p116_sort_array_entail_wit_5.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval arr_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval 0 0).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.undef_seg retval 0 arr_size_pre).
  - split_pures; try lia.
    unfold sort_score_prefix_116.
    simpl.
    lia.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_7 : p116_sort_array_entail_wit_7.
Proof.
  pre_process.
  Exists score_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.seg bin 0 i score_l_2).
    cancel (IntArray.undef_seg bin i arr_size_pre).
  - split_pures; auto.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_8 : p116_sort_array_entail_wit_8.
Proof.
  pre_process.
  Exists score_l_2.
  assert (Hxrange : 0 <= Znth i input_l 0 < INT_MAX).
  {
    match goal with
    | Hrange : sort_array_116_int_range input_l |- _ =>
        apply Hrange; lia
    end.
  }
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.seg bin 0 i score_l_2).
    cancel (IntArray.undef_seg bin i arr_size_pre).
  - split_pures; try lia.
    + unfold bit_count_state_at_116, bit_count_state_116.
      repeat split; try lia.
      exists bit_fuel_116.
      split.
      * vm_compute. lia.
      * rewrite Z.abs_eq by lia.
        unfold bit_count_116.
        reflexivity.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_9 : p116_sort_array_entail_wit_9.
Proof.
  pre_process.
  Exists score_l_2.
  match goal with
  | Hstate : bit_count_state_at_116 i input_l n b |- _ =>
      unfold bit_count_state_at_116, bit_count_state_116 in Hstate;
      destruct Hstate as [Hxrange [Hnrange [Hbrange [fuel [Hfuel Hloop]]]]]
  end.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.seg bin 0 i score_l_2).
    cancel (IntArray.undef_seg bin i arr_size_pre).
  - split_pures; try lia.
    + assert (Hmod : 0 <= n mod 2 < 2) by (apply Z.mod_pos_bound; lia).
      lia.
    + unfold bit_count_state_at_116, bit_count_state_116.
      repeat split; try lia.
      destruct fuel as [|fuel']; simpl in Hfuel.
      * lia.
      * exists fuel'.
        split.
        -- assert (Hpow : 2 ^ Z.of_nat (S fuel') = 2 * 2 ^ Z.of_nat fuel') by (simpl; lia).
           rewrite Hpow in Hfuel.
           assert (n / 2 < 2 ^ Z.of_nat fuel').
           { nia. }
           exact H.
        -- simpl in Hloop.
           rewrite Z.leb_gt in Hloop by lia.
           exact Hloop.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_10 : p116_sort_array_entail_wit_10.
Proof.
  pre_process.
  assert (Hn0 : n = 0) by lia.
  subst n.
  Exists (score_l_2 ++ b :: nil).
  match goal with
  | Hstate : bit_count_state_at_116 i input_l 0 b |- _ =>
      unfold bit_count_state_at_116, bit_count_state_116 in Hstate;
      destruct Hstate as [Hxrange [_ [_ [fuel [_ Hloop]]]]]
  end.
  sep_apply (IntArray.seg_merge_to_seg bin 0 i (i + 1) score_l_2 (b :: nil)).
  2: { lia. }
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.seg bin 0 (i + 1) (score_l_2 ++ b :: nil)).
    cancel (IntArray.undef_seg bin (i + 1) arr_size_pre).
  - split_pures; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with
      | Hscore : sort_score_prefix_116 i input_l score_l_2 |- _ =>
          unfold sort_score_prefix_116 in Hscore;
          destruct Hscore as [_ [Hlen _]]
      end.
      lia.
    + match goal with
      | Hscore : sort_score_prefix_116 i input_l score_l_2 |- _ =>
          unfold sort_score_prefix_116 in Hscore;
          destruct Hscore as [Hscore_lo [Hscore_len Hscore_eq]]
      end.
      unfold sort_score_prefix_116.
      split; [lia|].
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hscore_len.
        lia.
      * rewrite Hscore_eq.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        rewrite Hloop.
        simpl.
        reflexivity.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_12 : p116_sort_array_entail_wit_12.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  Exists score_l_2.
  Exists input_l.
  match goal with
  | Hscore : sort_score_prefix_116 arr_size_pre input_l score_l_2 |- _ =>
      unfold sort_score_prefix_116 in Hscore;
      destruct Hscore as [Hscore_lo [Hscore_len Hscore_eq]]
  end.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full bin 0 arr_size_pre score_l_2).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre input_l).
    cancel (IntArray.full bin arr_size_pre score_l_2).
  - split_pures; try lia.
    + exact Hscore_len.
    + unfold sort_outer_state_116, bubble_outer_prefix_116.
      split; [lia|].
      split; [lia|].
      split; [exact Hscore_len|].
      split.
      * simpl. reflexivity.
      * rewrite Hscore_eq.
        rewrite (sublist_self input_l arr_size_pre) by lia.
        reflexivity.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_13 : p116_sort_array_entail_wit_13.
Proof.
  pre_process.
  Exists score_l_2.
  Exists output_l_2.
  match goal with
  | Houter : sort_outer_state_116 i input_l output_l_2 score_l_2 |- _ =>
      unfold sort_outer_state_116 in Houter;
      destruct Houter as [Hi0 [Hout_len [Hscore_len [Hout_eq Hscore_eq]]]]
  end.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre output_l_2).
    cancel (IntArray.full bin arr_size_pre score_l_2).
  - split_pures; try lia.
    + unfold sort_inner_state_116, bubble_inner_prefix_116.
      repeat split; try lia.
      * exact Hout_len.
      * exact Hscore_len.
      * simpl. exact Hout_eq.
      * exact Hscore_eq.
Qed.

Lemma proof_of_p116_sort_array_entail_wit_14 : p116_sort_array_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_p116_sort_array_entail_wit_15_1 : p116_sort_array_entail_wit_15_1.
Proof. Admitted. 

Lemma proof_of_p116_sort_array_entail_wit_15_2 : p116_sort_array_entail_wit_15_2.
Proof. Admitted. 

Lemma proof_of_p116_sort_array_entail_wit_15_3 : p116_sort_array_entail_wit_15_3.
Proof. Admitted. 

Lemma proof_of_p116_sort_array_entail_wit_15_4 : p116_sort_array_entail_wit_15_4.
Proof. Admitted. 

Lemma proof_of_p116_sort_array_entail_wit_17 : p116_sort_array_entail_wit_17.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  Exists score_l_2.
  Exists output_l_2.
  match goal with
  | Houter : sort_outer_state_116 arr_size_pre input_l output_l_2 score_l_2 |- _ =>
      unfold sort_outer_state_116 in Houter;
      destruct Houter as [_ [Hout_len [Hscore_len [Hout_eq Hscore_eq]]]]
  end.
  split_pure_spatial.
  - cancel ((( &( "i" ) )) # Int  |-> arr_size_pre).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.full data arr_size_pre output_l_2).
    cancel (IntArray.full bin arr_size_pre score_l_2).
  - split_pures; try lia.
    + exact Hout_len.
    + exact Hscore_len.
    + unfold problem_116_spec, bubble_sort_116.
      exact Hout_eq.
Qed.

Lemma proof_of_p116_sort_array_partial_solve_wit_7_pure : p116_sort_array_partial_solve_wit_7_pure.
Proof.
  pre_process.
  match goal with
  | Hrange : sort_array_116_int_range input_l |- _ =>
      specialize (Hrange i)
  end.
  split_pures.
  - apply Hrange; lia.
  - apply Hrange; lia.
Qed.
