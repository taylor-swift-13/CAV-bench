Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_02053422620_p079_decimal_to_binary Require Import p079_decimal_to_binary_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p079_decimal_to_binary_safety_wit_31 : p079_decimal_to_binary_safety_wit_31.
Proof.
  pre_process.
  subst.
  eapply derivable1_trans.
  2: {
    apply derivable1_sepcon_mono.
    2: entailer!.
    entailer!; lia.
  }
  entailer!; lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_36 : p079_decimal_to_binary_safety_wit_36.
Proof. pre_process. split_pures; dump_pre_spatial; lia. Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_39 : p079_decimal_to_binary_safety_wit_39.
Proof. pre_process. split_pures; dump_pre_spatial; lia. Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_42 : p079_decimal_to_binary_safety_wit_42.
Proof. pre_process. split_pures; dump_pre_spatial; lia. Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_45 : p079_decimal_to_binary_safety_wit_45.
Proof. pre_process. split_pures; dump_pre_spatial; lia. Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_52 : p079_decimal_to_binary_safety_wit_52.
Proof. pre_process. split_pures; dump_pre_spatial; lia. Qed.
