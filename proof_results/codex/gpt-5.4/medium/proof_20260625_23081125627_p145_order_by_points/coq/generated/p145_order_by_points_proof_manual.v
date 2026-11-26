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
From SimpleC.EE.CAV.proof_20260625_23081125627_p145_order_by_points Require Import p145_order_by_points_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p145_order_by_points.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_22 : signed_digit_score_safety_wit_22.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hrem : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [Hrem_lo Hrem_hi].
    assert (Hsmall : sum + t % 10 <= 110) by lia.
    eapply Z.le_trans; [exact Hsmall | lia].
  - dump_pre_spatial.
    assert (Hrem : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [Hrem_lo Hrem_hi].
    assert (Hsmall : -100 <= sum + t % 10) by lia.
    lia.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_1 : signed_digit_score_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_2 : signed_digit_score_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_3_1 : signed_digit_score_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_3_2 : signed_digit_score_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_4 : signed_digit_score_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_5_1 : signed_digit_score_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_5_2 : signed_digit_score_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_5_3 : signed_digit_score_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_6 : signed_digit_score_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_return_wit_1 : signed_digit_score_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_1 : p145_order_by_points_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 nums_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 nums_size_pre).
  Exists nil.
  Exists nil.
  rewrite (IntArray.seg_empty retval_2 0 0).
  rewrite (IntArray.seg_empty retval_3 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 nums_size_pre).
    cancel (IntArray.undef_seg retval_3 0 nums_size_pre).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "size")) # Int |-> nums_size_pre).
    cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold order_copy_prefix.
      simpl.
      repeat split; try lia; reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p145_order_by_points_entail_wit_2 : p145_order_by_points_entail_wit_2.
Proof.
  pre_process.
  Exists (score_l_2 ++ cons retval nil).
  Exists (output_l_2 ++ cons (Znth i input_l 0) nil).
  split_pure_spatial.
  - cancel (IntArray.seg score 0 (i + 1) (score_l_2 ++ cons retval nil)).
    cancel (IntArray.undef_seg score (i + 1) nums_size_pre).
    cancel (IntArray.full nums_pre nums_size_pre input_l).
    cancel (IntArray.seg data 0 (i + 1) (output_l_2 ++ cons (Znth i input_l 0) nil)).
    cancel (IntArray.undef_seg data (i + 1) nums_size_pre).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size")) # Int |-> nums_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, H11.
      lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, H12.
      lia.
    + dump_pre_spatial.
      unfold order_copy_prefix in H13.
      destruct H13 as (_ & Hout_len & Hscore_len & Hout & Hscore).
      unfold order_copy_prefix.
      repeat split.
      * lia.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hout_len; lia.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hscore_len; lia.
      * rewrite Hout.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      * rewrite Hscore.
        unfold signed_digit_score_result in H.
        destruct H as (_ & _ & _ & Hretval).
        subst retval.
        rewrite map_app.
        simpl.
        reflexivity.
Qed.

Lemma proof_of_p145_order_by_points_entail_wit_4 : p145_order_by_points_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = nums_size_pre) by lia.
  subst i.
  unfold order_copy_prefix in H13.
  destruct H13 as (_ & Hout_len & Hscore_len & Hout & Hscore).
  rewrite Hout_len in *.
  rewrite Hscore_len in *.
  rewrite IntArray.undef_seg_empty.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full data 0 nums_size_pre output_l_2).
  replace (data + 0 * sizeof(INT)) with data by lia.
  sep_apply_l_atomic (IntArray.seg_to_full score 0 nums_size_pre score_l_2).
  replace (score + 0 * sizeof(INT)) with score by lia.
  Exists score_l_2.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.full data nums_size_pre output_l_2).
    cancel (IntArray.full score nums_size_pre score_l_2).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size")) # Int |-> nums_size_pre).
    cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      unfold order_sort_outer_state.
      repeat split.
      * lia.
      * exact H10.
      * exact H11.
      * rewrite Hout.
        unfold bubble_outer_prefix_145.
        rewrite Z2Nat.id by lia.
        simpl.
        rewrite sublist_self by lia.
        exact H5.
      * rewrite Hscore.
        rewrite Hout.
        reflexivity.
Qed.

Lemma proof_of_p145_order_by_points_entail_wit_5 : p145_order_by_points_entail_wit_5.
Proof.
  pre_process.
  Exists score_l_2.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.full data nums_size_pre output_l_2).
    cancel (IntArray.full score nums_size_pre score_l_2).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size")) # Int |-> nums_size_pre).
    cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      unfold order_sort_inner_state in H13.
      destruct H13 as (_ & _ & Hlen_out & Hlen_score & Hout & Hscore).
      unfold order_sort_inner_state.
      repeat split.
      * lia.
      * lia.
      * exact Hlen_out.
      * exact Hlen_score.
      * rewrite Hout.
        unfold bubble_inner_prefix_145.
        rewrite Z.sub_1_r.
        rewrite Z2Nat.inj_add by lia.
        simpl.
        reflexivity.
      * rewrite Hscore.
        reflexivity.
Qed.

Lemma proof_of_p145_order_by_points_entail_wit_6 : p145_order_by_points_entail_wit_6.
Proof.
  pre_process.
  assert (Hj : j = nums_size_pre) by lia.
  subst j.
  Exists score_l_2.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((( &( "j" ) )) # Int |-> nums_size_pre).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size")) # Int |-> nums_size_pre).
    cancel (IntArray.full nums_pre nums_size_pre input_l).
    cancel (IntArray.full data nums_size_pre output_l_2).
    cancel (IntArray.full score nums_size_pre score_l_2).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. unfold order_sort_outer_state in H15; tauto.
Qed.

Lemma proof_of_p145_order_by_points_entail_wit_7_1 : p145_order_by_points_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_7_2 : p145_order_by_points_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_9 : p145_order_by_points_entail_wit_9.
Proof.
  pre_process.
  assert (Hi : i = nums_size_pre) by lia.
  subst i.
  Exists score_l_2.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((( &( "i" ) )) # Int |-> nums_size_pre).
    cancel ((&( out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&( out # "<anonymous struct>" ->ₛ "size")) # Int |-> nums_size_pre).
    cancel (IntArray.full nums_pre nums_size_pre input_l).
    cancel (IntArray.full data nums_size_pre output_l_2).
    cancel (IntArray.full score nums_size_pre score_l_2).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      unfold order_sort_outer_state in H12.
      destruct H12 as (_ & _ & _ & Hout & Hscore).
      unfold problem_145_spec.
      subst output_l_2 score_l_2.
      unfold bubble_outer_prefix_145.
      unfold order_by_points_impl, bubble_sort_points.
      rewrite Z2Nat.id by lia.
      rewrite H5.
      rewrite Zlength_correct.
      rewrite Nat2Z.id.
      reflexivity.
Qed.

Lemma proof_of_p145_order_by_points_partial_solve_wit_7_pure : p145_order_by_points_partial_solve_wit_7_pure.
Proof.
  pre_process.
  unfold order_by_points_int_range in H7.
  specialize (H7 i).
  assert (0 <= i < Zlength input_l) by (rewrite <- H5; lia).
  specialize (H7 H8).
  destruct H7 as [Hrange Habs].
  split_pures.
  - dump_pre_spatial. exact Habs.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.
