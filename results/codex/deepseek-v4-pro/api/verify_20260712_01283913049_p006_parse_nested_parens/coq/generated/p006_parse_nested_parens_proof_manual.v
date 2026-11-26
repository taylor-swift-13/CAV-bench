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
From SimpleC.EE.CAV.verify_20260712_01283913049_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p006_parse_nested_parens.
Local Open Scope sac.

Lemma proof_of_p006_parse_nested_parens_safety_wit_14 : p006_parse_nested_parens_safety_wit_14.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Proof.
  pre_process.
  Exists 0.
  split_pure_spatial.
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (IntArray.undef_seg retval_2 0 len).
    cancel (IntArray.seg_shape retval_2 0 0).
    cancel_store_val.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Proof.
  pre_process.
  Exists (out_size_2 + 1).
  split_pure_spatial.
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (IntArray.seg_shape data 0 (out_size_2 + 1)).
    cancel (IntArray.undef_seg data (out_size_2 + 1) len).
    cancel_store_val.
    cancel_store_val.
Qed.

Lemma proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Proof.
  pre_process.
  Exists data_2.
  Exists (paren_output l).
  Exists (out_size + 1).
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial.
      exact H0.
    + dump_pre_spatial.
      exact H1.
    + dump_pre_spatial.
      reflexivity.
    + lia.
    + lia.
    + admit.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (IntArray.seg_shape data_2 0 (out_size + 1)).
    cancel (IntArray.undef_seg data_2 (out_size + 1) len).
    cancel_store_val.
    cancel_store_val.
Admitted.

Lemma proof_of_p006_parse_nested_parens_return_wit_2 : p006_parse_nested_parens_return_wit_2.
Proof.
  pre_process.
  Exists data_2.
  Exists (paren_output l).
  Exists out_size.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial.
      exact H0.
    + dump_pre_spatial.
      exact H1.
    + dump_pre_spatial.
      reflexivity.
    + lia.
    + lia.
    + admit.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (IntArray.seg_shape data_2 0 out_size).
    cancel (IntArray.undef_seg data_2 out_size len).
    cancel_store_val.
    cancel_store_val.
Admitted.
