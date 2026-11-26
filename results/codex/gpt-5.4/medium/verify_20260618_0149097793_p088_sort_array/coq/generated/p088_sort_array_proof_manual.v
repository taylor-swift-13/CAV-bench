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
From SimpleC.EE.CAV.verify_20260618_0149097793_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p088_sort_array.
Local Open Scope sac.

Lemma proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Proof.
  pre_process.
  match goal with
  | Hrange_sum : sort_array_input_range input_l |- _ =>
      unfold sort_array_input_range in Hrange_sum;
      destruct Hrange_sum as [Hrange Hsum]
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Heq : array_size_pre = Zlength input_l |- _ => rewrite Heq in *
    end.
    apply Hsum.
    lia.
  - dump_pre_spatial.
    match goal with
    | Heq : array_size_pre = Zlength input_l |- _ => rewrite Heq in *
    end.
    assert (Hz0 : 0 <= Znth 0 input_l 0) by
      (specialize (Hrange 0 ltac:(lia)); lia).
    assert (Hzlast : 0 <= Znth (Zlength input_l - 1) input_l 0) by
      (specialize (Hrange (Zlength input_l - 1) ltac:(lia)); lia).
    lia.
Qed.

Lemma proof_of_p088_sort_array_safety_wit_21 : p088_sort_array_safety_wit_21.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi1 : i + 1 <= array_size_pre ÷ 2) by lia.
    assert (Hdiv : array_size_pre ÷ 2 < array_size_pre).
    { eapply Z.quot_lt_upper_bound with (b := 2) (q := array_size_pre); lia. }
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 array_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_10 : p088_sort_array_entail_wit_10.
Proof.
  pre_process.
  Exists sorted_l_2.
  entailer!.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_11 : p088_sort_array_entail_wit_11.
Proof.
  pre_process.
  assert (Hstep :
    reverse_loop array_size_pre (i + 1) sorted_l_2 =
    reverse_step array_size_pre i (reverse_loop array_size_pre i sorted_l_2)).
  {
    unfold reverse_loop.
    rewrite Z2Nat.inj_add by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  Exists sorted_l_2.
  rewrite Hstep in *.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.
