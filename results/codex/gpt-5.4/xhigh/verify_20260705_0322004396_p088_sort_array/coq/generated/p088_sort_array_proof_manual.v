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
From SimpleC.EE.CAV.verify_20260705_0322004396_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p088_sort_array.
Local Open Scope sac.

Lemma proof_of_array_copy1_entail_wit_1 : array_copy1_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg dest_pre n_pre).
  change (sublist 0 0 l) with (@nil Z).
  rewrite (IntArray.seg_empty dest_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg dest_pre 0 n_pre).
    cancel (IntArray.full src_pre n_pre l).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_array_copy1_entail_wit_2 : array_copy1_entail_wit_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength src_pre).
  Intros_p Hsrc_len.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2: {
    assert (Hi_len : i < Zlength l) by lia.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg dest_pre 0 (i + 1) (sublist 0 i l ++ Znth i l 0 :: nil)).
    cancel (IntArray.full src_pre n_pre l).
    cancel (IntArray.undef_seg dest_pre (i + 1) n_pre).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_array_copy1_return_wit_1 : array_copy1_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_length src_pre).
  Intros_p Hlen.
  assert (Hi : i = n_pre) by lia.
  subst i.
  assert (HlenZ : Zlength l = n_pre) by (pose proof (Zlength_correct l); lia).
  rewrite (sublist_self l n_pre) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full dest_pre 0 n_pre l).
  replace (dest_pre + 0 * sizeof ( INT )) with dest_pre by lia.
  rewrite Z.sub_0_r.
  cancel (IntArray.full dest_pre n_pre l).
  cancel (IntArray.full src_pre n_pre l).
Qed.

Lemma proof_of_p088_sort_array_safety_wit_3 : p088_sort_array_safety_wit_3.
Proof.
  pre_process.
  destruct H5 as [Hrange Hsum].
  split_pures.
  - dump_pre_spatial.
    rewrite H3.
    apply Hsum.
    lia.
  - dump_pre_spatial.
    assert (Hhd : 0 <= Znth 0 input_l 0 <= INT_MAX).
    { apply Hrange. lia. }
    assert (Hlast : 0 <= Znth (array_size_pre - 1) input_l 0 <= INT_MAX).
    { apply Hrange. lia. }
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_3 : p088_sort_array_entail_wit_3.
Proof.
  pre_process.
  Exists sorted_l_2.
  change (reverse_loop array_size_pre 0 sorted_l_2) with sorted_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data array_size_pre sorted_l_2).
  - repeat split_pures.
    all: try (dump_pre_spatial; auto; try lia).
    dump_pre_spatial.
    match goal with
    | Himp : ((0 < ?n /\ (((Znth 0 ?input 0) + (Znth (?n - 1) ?input 0)) mod 2 = 0)) ->
              problem_88_spec ?input (reverse_loop ?n (?n ÷ 2) ?sorted)) |-
              problem_88_spec ?input (reverse_loop ?n (?n ÷ 2) ?sorted) =>
        apply Himp; split; lia
    end.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hstep :
    reverse_loop array_size_pre (i + 1) sorted_l_2 =
    replace_Znth (array_size_pre - 1 - i)
      (Znth i (reverse_loop array_size_pre i sorted_l_2) 0)
      (replace_Znth i
        (Znth (array_size_pre - 1 - i) (reverse_loop array_size_pre i sorted_l_2) 0)
        (reverse_loop array_size_pre i sorted_l_2))).
  {
    unfold reverse_loop, reverse_step.
    rewrite Z2Nat.inj_add by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  rewrite Hstep.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel
      (IntArray.full data array_size_pre
        (replace_Znth (array_size_pre - 1 - i)
          (Znth i (reverse_loop array_size_pre i sorted_l_2) 0)
          (replace_Znth i
            (Znth (array_size_pre - 1 - i) (reverse_loop array_size_pre i sorted_l_2) 0)
            (reverse_loop array_size_pre i sorted_l_2)))).
  - repeat split_pures.
    all: (dump_pre_spatial; auto; try lia).
Qed.

Lemma proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = array_size_pre ÷ 2) by lia.
  Exists (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l).
  Exists data_2.
  rewrite Hi.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data_2 array_size_pre (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l)).
  - repeat split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | Hspec : problem_88_spec input_l (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l) |- _ =>
          destruct Hspec as [Hperm _];
          pose proof (Permutation_length Hperm) as Hperm_len;
          apply f_equal with (f := Z.of_nat) in Hperm_len;
          repeat rewrite <- Zlength_correct in Hperm_len;
          rewrite <- H4 in Hperm_len;
          exact Hperm_len
      end.
    + dump_pre_spatial.
      match goal with
      | Hspec : problem_88_spec input_l (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l) |- _ =>
          exact Hspec
      end.
Qed.

Lemma proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  Exists data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data_2 array_size_pre sorted_l).
  - repeat split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      match goal with
      | Hlen : array_size_pre = Zlength sorted_l |- _ => exact Hlen
      end.
    + dump_pre_spatial.
      match goal with
      | Himp : (((?n = 0) \/ (((Znth 0 ?input 0) + (Znth (?n - 1) ?input 0)) mod 2 <> 0)) ->
                problem_88_spec ?input ?sorted) |- problem_88_spec ?input ?sorted =>
          apply Himp; right; exact H
      end.
Qed.

Lemma proof_of_p088_sort_array_return_wit_3 : p088_sort_array_return_wit_3.
Proof.
  pre_process.
  assert (Hnil_len : Zlength input_l = 0).
  { rewrite <- H.
    symmetry.
    exact H5. }
  apply Zlength_nil_inv in Hnil_len.
  subst input_l.
  Exists (@nil Z).
  Exists retval_2.
  change (IntArray.full retval_2 array_size_pre nil) with emp.
  rewrite H.
  rewrite IntArray.undef_full_empty.
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre nil).
  - repeat split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      unfold problem_88_spec.
      split.
      * apply Permutation_refl.
      * reflexivity.
Qed.
