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
From SimpleC.EE.CAV.verify_20260626_1952125871_p115_max_fill Require Import p115_max_fill_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p115_max_fill.
Local Open Scope sac.

Lemma proof_of_max_fill_safety_wit_6 : max_fill_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    specialize (PreH15 i j).
    assert (0 <= Znth j (Znth i rows __default__List_Z) 0 <= 1) by (apply PreH15; lia).
    lia.
  - dump_pre_spatial.
    specialize (PreH15 i j).
    assert (0 <= Znth j (Znth i rows __default__List_Z) 0 <= 1) by (apply PreH15; lia).
    lia.
Qed.

Lemma proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Proof.
  pre_process.
  assert (Htrip :
    0 <= row_trip_z (Znth i rows __default__List_Z) capacity_pre <= grid_cols_pre).
  {
    assert (Hsum_nonneg : 0 <= row_sum_prefix_z (Znth i rows __default__List_Z) grid_cols_pre)
      by (rewrite <- PreH18; exact PreH19).
    assert (Hsum_bound : row_sum_prefix_z (Znth i rows __default__List_Z) grid_cols_pre <= grid_cols_pre)
      by (rewrite <- PreH18; exact PreH20).
    eapply row_trip_z_nonneg_bound.
    1: lia.
    1: lia.
    1: exact PreH17.
    1: exact Hsum_nonneg.
    exact Hsum_bound.
  }
  assert (Hexpr :
    row_trip_z (Znth i rows __default__List_Z) capacity_pre =
    Z.quot (sum - 1) capacity_pre + 1).
  {
    rewrite (row_trip_z_of_sum_prefix (Znth i rows __default__List_Z) grid_cols_pre capacity_pre sum PreH17 PreH18).
    destruct (Z.eqb_spec sum 0); lia.
  }
  rewrite Hexpr in Htrip.
  destruct Htrip as [Htrip_lo Htrip_hi].
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : out + ((sum - 1) ÷ capacity_pre + 1) <= (i * grid_cols_pre) + grid_cols_pre) by lia.
    apply (Z.le_trans _ ((i * grid_cols_pre) + grid_cols_pre) _ Hbound).
    nia.
  - dump_pre_spatial.
    assert (0 <= out + ((sum - 1) ÷ capacity_pre + 1)) by lia.
    apply (Z.le_trans _ 0 _).
    + lia.
    + exact H.
Qed.

Lemma proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Proof.
  pre_process.
  assert (Htrip :
    0 <= row_trip_z (Znth i rows __default__List_Z) capacity_pre <= grid_cols_pre).
  {
    assert (Hsum_nonneg : 0 <= row_sum_prefix_z (Znth i rows __default__List_Z) grid_cols_pre)
      by (rewrite <- PreH18; exact PreH19).
    assert (Hsum_bound : row_sum_prefix_z (Znth i rows __default__List_Z) grid_cols_pre <= grid_cols_pre)
      by (rewrite <- PreH18; exact PreH20).
    eapply row_trip_z_nonneg_bound.
    1: lia.
    1: lia.
    1: exact PreH17.
    1: exact Hsum_nonneg.
    exact Hsum_bound.
  }
  assert (Hexpr :
    row_trip_z (Znth i rows __default__List_Z) capacity_pre =
    Z.quot (sum - 1) capacity_pre + 1).
  {
    rewrite (row_trip_z_of_sum_prefix (Znth i rows __default__List_Z) grid_cols_pre capacity_pre sum PreH17 PreH18).
    destruct (Z.eqb_spec sum 0); lia.
  }
  rewrite Hexpr in Htrip.
  destruct Htrip as [Htrip_lo Htrip_hi].
  split_pures.
  - dump_pre_spatial.
    apply (Z.le_trans _ grid_cols_pre _ Htrip_hi).
    lia.
  - dump_pre_spatial.
    apply (Z.le_trans _ 0 _).
    + lia.
    + exact Htrip_lo.
Qed.

Lemma proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Proof.
  pre_process.
  prop_apply (IntPtrArray2.full_Zlength grid_pre grid_rows_pre rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre i grid_rows_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change
      (IntPtrArray2.ElemArray.full row_ptr
         (Zlength (Znth i rows __default__List_Z))
         (Znth i rows __default__List_Z))
      with (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z)) (Znth i rows __default__List_Z)).
    split_pure_spatial.
    + rewrite sizeof_ptr.
      entailer!.
    + entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  pre_process.
  Exists row_ptr_2.
  split_pure_spatial.
  - entailer!.
  - entailer!.
    + rewrite PreH17, row_sum_prefix_z_0. lia.
    + rewrite PreH17, row_sum_prefix_z_0. lia.
Qed.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  pre_process.
  prop_apply (IntPtrArray2.full_Zlength grid_pre grid_rows_pre rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre i grid_rows_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change
      (IntPtrArray2.ElemArray.full row_ptr
         (Zlength (Znth i rows __default__List_Z))
         (Znth i rows __default__List_Z))
      with (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z)) (Znth i rows __default__List_Z)).
    split_pure_spatial.
    + dump_pre_spatial. lia.
    + split_pure_spatial.
      * rewrite sizeof_ptr. cancel.
      * split_pures.
        -- dump_pre_spatial.
           specialize (PreH15 i j).
           assert (0 <= Znth j (Znth i rows __default__List_Z) 0 <= 1) by (apply PreH15; lia).
           lia.
        -- dump_pre_spatial.
           specialize (PreH15 i j).
           assert (0 <= Znth j (Znth i rows __default__List_Z) 0 <= 1) by (apply PreH15; lia).
           lia.
        -- dump_pre_spatial.
           rewrite PreH20.
           symmetry.
           apply row_sum_prefix_z_step.
           rewrite PreH16. lia.
Qed.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - pose proof (IntPtrArray2.missing_i_merge_to_full
      grid_pre i grid_rows_pre row_ptr rows (Znth i rows __default__List_Z)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    change
      (IntPtrArray2.ElemArray.full row_ptr
         (Zlength (Znth i rows __default__List_Z))
         (Znth i rows __default__List_Z))
      with (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z)) (Znth i rows __default__List_Z)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (IntPtrArray2.full grid_pre grid_rows_pre rows).
  - split_pures.
    + dump_pre_spatial.
      assert (j = grid_cols_pre) by lia.
      subst j. reflexivity.
    + dump_pre_spatial. exact PreH15.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntPtrArray2.full grid_pre grid_rows_pre rows).
  - split_pures.
    + dump_pre_spatial.
      rewrite <- PreH18.
      eapply trips_prefix_z_nonneg_bound_step; try lia.
    + dump_pre_spatial.
      rewrite <- PreH18.
      eapply trips_prefix_z_nonneg_bound_step; try lia.
    + dump_pre_spatial.
      rewrite trips_prefix_z_step_from_sum with (n := grid_cols_pre) by lia.
      rewrite PreH18.
      replace (if sum =? 0 then 0 else Z.quot (sum - 1) capacity_pre + 1)
        with (Z.quot (sum - 1) capacity_pre + 1) by (destruct (sum =? 0) eqn:Hs; [apply Z.eqb_eq in Hs; lia|reflexivity]).
      lia.
    + dump_pre_spatial. exact PreH13.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process.
  assert (Hsum0 : sum = 0) by lia.
  split_pure_spatial.
  - cancel (IntPtrArray2.full grid_pre grid_rows_pre rows).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite trips_prefix_z_step_from_sum with (n := grid_cols_pre) by lia.
      rewrite Hsum0.
      reflexivity.
    + dump_pre_spatial. exact PreH13.
Qed.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntPtrArray2.full grid_pre grid_rows_pre rows).
  - dump_pre_spatial.
    assert (Hi : i = grid_rows_pre) by lia.
    subst i.
    eapply problem_115_spec_z_of_trips_prefix; try eassumption.
    + lia.
    + reflexivity.
    + intros r c Hr Hc.
      specialize (PreH13 r c).
      assert (0 <= Znth c (Znth r rows __default__List_Z) 0 <= 1) by (apply PreH13; lia).
      lia.
Qed.
