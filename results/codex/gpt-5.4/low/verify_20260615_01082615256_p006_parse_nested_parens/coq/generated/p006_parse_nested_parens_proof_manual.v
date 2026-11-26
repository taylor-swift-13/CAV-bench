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
From SimpleC.EE.CAV.verify_20260615_01082615256_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p006_parse_nested_parens.
Local Open Scope sac.

Lemma proof_of_p006_parse_nested_parens_entail_wit_1 :
  p006_parse_nested_parens_entail_wit_1.
Proof.
  pre_process.
  subst paren_string_pre.
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (&((retval)  # "<anonymous struct>" ->ₛ "data") # Ptr  |->_).
    cancel (&((retval)  # "<anonymous struct>" ->ₛ "size") # Int  |->_).
    cancel ((( &( "paren_string" ) )) # Ptr  |-> orig).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2 :
  p006_parse_nested_parens_entail_wit_2.
Proof.
  pre_process.
  Right.
  Exists 0.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval len).
    cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (&((out)  # "<anonymous struct>" ->ₛ "data") # Ptr  |-> retval).
    cancel (&((out)  # "<anonymous struct>" ->ₛ "size") # Int  |-> 0).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - repeat split_pures; dump_pre_spatial; try lia.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_3_1 :
  p006_parse_nested_parens_entail_wit_3_1.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_3_2 :
  p006_parse_nested_parens_entail_wit_3_2.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_1 :
  p006_parse_nested_parens_entail_wit_6_1.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_2 :
  p006_parse_nested_parens_entail_wit_6_2.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_3 :
  p006_parse_nested_parens_entail_wit_6_3.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_4 :
  p006_parse_nested_parens_entail_wit_6_4.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_5 :
  p006_parse_nested_parens_entail_wit_6_5.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_6 :
  p006_parse_nested_parens_entail_wit_6_6.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_7 :
  p006_parse_nested_parens_entail_wit_6_7.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_8 :
  p006_parse_nested_parens_entail_wit_6_8.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_9 :
  p006_parse_nested_parens_entail_wit_6_9.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_10 :
  p006_parse_nested_parens_entail_wit_6_10.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_6_11 :
  p006_parse_nested_parens_entail_wit_6_11.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_7_1 :
  p006_parse_nested_parens_entail_wit_7_1.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_7_2 :
  p006_parse_nested_parens_entail_wit_7_2.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_9_1 :
  p006_parse_nested_parens_entail_wit_9_1.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_9_2 :
  p006_parse_nested_parens_entail_wit_9_2.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_9_3 :
  p006_parse_nested_parens_entail_wit_9_3.
Proof. pre_process. Qed.

Lemma proof_of_p006_parse_nested_parens_return_wit_1 :
  p006_parse_nested_parens_return_wit_1.
Proof. pre_process. Qed.
