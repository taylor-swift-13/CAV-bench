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
From SimpleC.EE.CAV.verify_20260623_17365315891_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p070_strange_sort_list.
Local Open Scope sac.

Lemma proof_of_p070_strange_sort_list_entail_wit_1 : p070_strange_sort_list_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  change (sublist 0 0 input_l) with (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  rewrite (IntArray.seg_empty retval_3 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_3 0 lst_size_pre).
    cancel (IntArray.undef_full retval_2 lst_size_pre).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; reflexivity).
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  Exists (app l_copied_2 (cons (Znth i input_l 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.seg sorted 0 (i + 1) (app l_copied_2 (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg sorted (i + 1) lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
      rewrite <- H8. simpl. lia.
    + assert (Hilt : i < Zlength input_l) by (rewrite <- H6; exact H).
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      rewrite <- H9. reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  destruct Hi.
  assert (Hlc : l_copied = input_l).
  { rewrite <- H9. rewrite sublist_self by exact H6. reflexivity. }
  destruct Hlc.
  split_pure_spatial.
  - auto.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  assert (Hsfl : sorted_full_l = sorted_l_2).
  { rewrite <- (sublist_self sorted_full_l lst_size_pre) at 1 by exact H0. exact H1. }
  subst sorted_full_l.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5 : p070_strange_sort_list_entail_wit_5.
Proof.
  pre_process.
  destruct (Z.eqb lst_size_pre 0) eqn:Hlsz.
  - apply Z.eqb_eq in Hlsz. subst lst_size_pre.
    Right.
    Exists 0 0 nil sorted_l_2.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; reflexivity); try reflexivity.
  - assert (Hlsz_pos : lst_size_pre > 0) by (apply Z.lt_le_trans with (m := 0); [lia | exact H3]).
    Left.
    Exists 0 0 nil sorted_l_2.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; reflexivity); try reflexivity.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_1 : p070_strange_sort_list_entail_wit_6_1.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_2 : p070_strange_sort_list_entail_wit_6_2.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_entail_wit_7_1 : p070_strange_sort_list_entail_wit_7_1.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  destruct Hi.
  Exists l_output.
  Exists sorted_l_2.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.full_to_seg data lst_size_pre l_output).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + exact H12.
    + unfold strange_output. exact H13.
    + rewrite <- H12.
      unfold strange_output, strange_output_prefix.
      rewrite Z2Nat.id by exact H7.
      remember (Z.to_nat lst_size_pre) as n.
      assert (Hlen : Zlength (strange_output_prefix_nat lst_size_pre n sorted_l_2) = lst_size_pre).
      { subst n. revert sorted_l_2.
        induction (Z.to_nat lst_size_pre) as [| n' IH]; intros sorted_l_2.
        - simpl. exact H7.
        - simpl. rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. simpl.
          assert (Hsucc : Z.to_nat lst_size_pre = S n') by (rewrite Heqn; reflexivity).
          rewrite Z2Nat.id in H7 by lia.
          rewrite Hsucc in IH.
          lia. }
      lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_7_2 : p070_strange_sort_list_entail_wit_7_2.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  destruct Hi.
  assert (Hlsz : lst_size_pre = 0) by exact H14.
  subst lst_size_pre.
  Exists l_output.
  Exists sorted_l_2.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.full_to_seg data 0 l_output).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + exact H12.
    + unfold strange_output, strange_output_prefix. simpl. exact H13.
    + simpl. rewrite <- H12. simpl. lia.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2.
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.
