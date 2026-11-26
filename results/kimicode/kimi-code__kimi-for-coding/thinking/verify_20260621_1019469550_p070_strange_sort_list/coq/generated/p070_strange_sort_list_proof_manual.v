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
From SimpleC.EE.CAV.verify_20260621_1019469550_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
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
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_3 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_3 0 lst_size_pre).
    cancel (IntArray.undef_full retval_2 lst_size_pre).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; try (dump_pre_spatial; try reflexivity; try lia; try assumption).
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  Exists (sublist 0 (i + 1) input_l).
  assert (Hlist : sublist 0 (i + 1) input_l = copied_l_2 ++ Znth i input_l 0 :: nil).
  {
    subst copied_l_2.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  rewrite <- Hlist.
  split_pure_spatial.
  - cancel (IntArray.seg sorted 0 (i + 1) (sublist 0 (i + 1) input_l)).
    cancel (IntArray.undef_seg sorted (i + 1) lst_size_pre).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> lst_size_pre).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; try (dump_pre_spatial; try reflexivity; try lia; try assumption).
    all: try (rewrite (Zlength_sublist0 (i + 1) input_l) by lia; reflexivity).
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  rewrite Hi in *.
  Exists copied_l_2.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (IntArray.seg sorted 0 lst_size_pre copied_l_2).
    cancel (IntArray.undef_full data lst_size_pre).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> lst_size_pre).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; try (dump_pre_spatial; try reflexivity; try lia; try assumption).
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_entail_wit_5_1 : p070_strange_sort_list_entail_wit_5_1.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_entail_wit_5_2 : p070_strange_sort_list_entail_wit_5_2.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_partial_solve_wit_6_pure : p070_strange_sort_list_partial_solve_wit_6_pure.
Proof. Admitted.

Lemma proof_of_p070_strange_sort_list_partial_solve_wit_11_pure : p070_strange_sort_list_partial_solve_wit_11_pure.
Proof. Admitted.
