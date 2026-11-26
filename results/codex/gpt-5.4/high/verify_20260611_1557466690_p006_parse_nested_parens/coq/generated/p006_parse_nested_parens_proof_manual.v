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
From SimpleC.EE.CAV.verify_20260611_1557466690_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p006_parse_nested_parens string_bridge.
Local Open Scope sac.

Lemma proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Proof.
  pre_process.
  subst retval_3.
  subst paren_string_pre.
  Exists 0.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 len).
  change (IntArray.full retval_2 0 nil) with (IntArray.seg retval_2 0 0 nil).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try assumption;
      try lia;
      unfold paren_prefix_output, paren_prefix_state, paren_state_out,
        paren_prefix_in_group, paren_state_in_group,
        paren_prefix_level, paren_state_level,
        paren_prefix_max, paren_state_max in *;
      try change (sublist 0 0 l) with (@nil Z);
      simpl in *;
      try reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2 : p006_parse_nested_parens_entail_wit_2.
Proof.
  pre_process.
  Exists output_l_2.
  Exists out_size_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_3 : p006_parse_nested_parens_entail_wit_3.
Proof.
  pre_process.
  Exists output_l_2.
  Exists out_size_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_5 : p006_parse_nested_parens_entail_wit_5.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists output_l_2.
  Exists out_size_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6 : p006_parse_nested_parens_entail_wit_6.
Proof.
  pre_process.
  assert (in_group = 1) by lia.
  subst in_group.
  Exists output_l_2.
  Exists out_size_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_partial_solve_wit_2_aux :
  p006_parse_nested_parens_partial_solve_wit_2_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p006_parse_nested_parens_partial_solve_wit_3_aux :
  p006_parse_nested_parens_partial_solve_wit_3_aux.
Proof.
  pre_process.
Qed.
