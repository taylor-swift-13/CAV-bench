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
From SimpleC.EE.CAV.verify_20260629_14503113252_p115_max_fill Require Import p115_max_fill_goal.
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
  assert (Hrow : Znth i rows __default__List_Z = Znth i rows nil).
  { apply Znth_indep. rewrite PreH12. lia. }
  assert (Hcell : 0 <= Znth j (Znth i rows nil) 0 <= 1).
  { rewrite <- Hrow. apply PreH15. lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Proof.
  pre_process.
  assert (Hquot_nonneg : 0 <= (sum - 1) ÷ capacity_pre).
  { apply Z.quot_le_lower_bound; lia. }
  assert (Hqbase : sum - 1 <= capacity_pre * (sum - 1)).
  { nia. }
  assert (Hquot_le : (sum - 1) ÷ capacity_pre <= sum - 1).
  { apply Z.quot_le_upper_bound; lia. }
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Proof.
  pre_process.
  assert (Hquot_nonneg : 0 <= (sum - 1) ÷ capacity_pre).
  { apply Z.quot_le_lower_bound; lia. }
  assert (Hqbase : sum - 1 <= capacity_pre * (sum - 1)).
  { nia. }
  assert (Hquot_le : (sum - 1) ÷ capacity_pre <= sum - 1).
  { apply Z.quot_le_upper_bound; lia. }
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre i grid_rows_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    unfold StorePtrAsElement.storeA.
    change
      (IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
         (Znth i rows __default__List_Z))
      with (IntArray.full row_ptr (Zlength (Znth i rows __default__List_Z))
         (Znth i rows __default__List_Z)).
    rewrite sizeof_ptr.
    entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Proof.
  pre_process.
  Exists row_ptr_2.
  entailer!.
Qed.

Lemma proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Proof.
  pre_process.
  Exists row_ptr_2.
  entailer!.
  - unfold row_sum_prefix_z in *.
    rewrite <- PreH22.
    rewrite Z2Nat.inj_add by lia.
    simpl firstn.
    simpl sum_z.
    lia.
  - lia.
  - assert (Hcell : 0 <= Znth j (Znth i rows nil) 0 <= 1) by (apply PreH15; lia).
    lia.
Qed.

Lemma proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Proof.
  pre_process.
  rewrite PreH21 in PreH1.
  assert (Hj : j = grid_cols_pre) by lia.
  subst j.
  split_pures.
  - reflexivity.
  - dump_pre_spatial. auto.
  - pose proof (IntPtrArray2.missing_i_merge_to_full
      grid_pre i grid_rows_pre row_ptr rows (Znth i rows nil)).
    unfold StorePtrAsElement.storeA in H.
    rewrite sizeof_ptr in H.
    change
      (IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (IntArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in H.
    sep_apply H; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Proof.
  pre_process.
  split_pures.
  - unfold trips_prefix_z.
    rewrite Z2Nat.inj_add by lia.
    rewrite firstn_all2 by lia.
    rewrite PreH10.
    change (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    rewrite firstn_S_app_1.
    rewrite map_app, fold_left_app.
    simpl.
    unfold row_trip_z.
    rewrite PreH19.
    rewrite Z.eqb_neq by lia.
    lia.
  - assert (Htrip_nonneg : 0 <= ((sum - 1) ÷ capacity_pre + 1)).
    { assert (0 <= (sum - 1) ÷ capacity_pre) by (apply Z.quot_le_lower_bound; lia). lia. }
    nia.
  - nia.
  - dump_pre_spatial. auto.
Qed.

Lemma proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Proof.
  pre_process.
  split_pures.
  - unfold trips_prefix_z.
    assert (Hsum0 : sum = 0) by lia.
    rewrite PreH18, Hsum0 in *.
    unfold row_sum_prefix_z in PreH19.
    unfold problem_115_pre_z in PreH11.
    rewrite Z2Nat.inj_add by lia.
    rewrite firstn_all2 by lia.
    rewrite PreH10.
    change (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    rewrite firstn_S_app_1.
    rewrite map_app, fold_left_app.
    simpl.
    unfold row_trip_z.
    assert (sum_z (Znth i rows nil) = 0) by lia.
    rewrite H in *.
    rewrite Z.eqb_refl.
    lia.
  - nia.
  - dump_pre_spatial. auto.
Qed.

Lemma proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Proof.
Admitted.
