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
From SimpleC.EE.CAV.verify_20260609_05492220133_p042_incr_list Require Import p042_incr_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p042_incr_list.
Local Open Scope sac.

Lemma proof_of_p042_incr_list_safety_wit_2 : p042_incr_list_safety_wit_2.
Proof.
  pre_process.
  match goal with
  | [ Hrange : list_incr_int_range input_l |- _ ] =>
      assert (Hbc : INT_MIN <= Znth i input_l 0 + 1 <= INT_MAX) by (apply Hrange; lia)
  end.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_1 : p042_incr_list_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists l_size_pre.
  Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_p042_incr_list_entail_wit_2 : p042_incr_list_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_to_seg l l_size input_l).
  sep_apply_l_atomic (IntArray.seg_split_to_missing_i l 0 i l_size input_l (Znth i input_l 0)); try lia.
  - entailer!.
  - Exists (out_l_2 ++ (Znth i input_l 0 + 1) :: nil).
    Exists l_size.
    Exists data.
    assert (Hrepl : replace_Znth i (Znth i input_l 0) input_l = input_l).
    { rewrite replace_Znth_Znth by lia. reflexivity. }
    repeat progress sepcon_assoc_change.
    split_pure_spatial.
    - rewrite H3, H4;
      sepcon_lift (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> l_size);
      sepcon_lift (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      sepcon_lift (IntArray.full l l_size input_l);
      repeat progress sepcon_assoc_change;
      sep_apply_l_atomic (IntArray.missing_i_merge_to_full l i l_size (Znth i input_l 0) input_l); try lia;
      Show.
    - rewrite H10; reflexivity.
    - rewrite H10; simpl; lia.
Qed.

Lemma proof_of_p042_incr_list_return_wit_1 : p042_incr_list_return_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_to_seg l l_size input_l).
  sep_apply_l_atomic (IntArray.seg_split_to_missing_i l 0 i l_size input_l (Znth i input_l 0)); try lia.
  sep_apply_l_atomic (IntArray.undef_seg_unfold data i l_size); try lia.
  cancel (IntArray.missing_i l i 0 l_size input_l).
  cancel (IntArray.undef_seg data (i + 1) l_size).
  cancel (IntArray.seg data 0 i out_l).
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_safety_wit_1 : p042_incr_list_safety_wit_1.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_safety_wit_3 : p042_incr_list_safety_wit_3.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_safety_wit_4 : p042_incr_list_safety_wit_4.
Proof.
  pre_process.
  sep_apply (IntArray.full_split_to_missing_i l i l_size input_l (Znth i input_l 0)); try lia.
  sep_apply_l_atomic (IntArray.undef_seg_unfold data i l_size); try lia.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_partial_solve_wit_1 : p042_incr_list_partial_solve_wit_1.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_partial_solve_wit_2_pure : p042_incr_list_partial_solve_wit_2_pure.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_partial_solve_wit_2 : p042_incr_list_partial_solve_wit_2.
Proof.
  intro Hpure.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p042_incr_list_partial_solve_wit_3 : p042_incr_list_partial_solve_wit_3.
Proof.
  pre_process.
  sep_apply (IntArray.full_split_to_missing_i l i l_size input_l (Znth i input_l 0)); try lia.
  cancel (IntArray.seg data 0 i out_l).
  cancel (IntArray.undef_seg data i l_size).
  cancel (IntArray.full l l_size input_l).
Qed.

Lemma proof_of_p042_incr_list_partial_solve_wit_4 : p042_incr_list_partial_solve_wit_4.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_seg_unfold data i l_size); try lia.
  cancel (IntArray.seg data 0 i out_l).
  cancel (IntArray.full l l_size input_l).
Qed.
