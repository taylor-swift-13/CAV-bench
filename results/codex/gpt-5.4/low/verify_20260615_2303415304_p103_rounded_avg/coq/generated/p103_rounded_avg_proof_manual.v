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
From SimpleC.EE.CAV.verify_20260615_2303415304_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p103_rounded_avg.
Require Import base_conversion_lib.
Local Open Scope sac.

Parameter proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Parameter proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Parameter proof_of_p103_rounded_avg_safety_wit_24 : p103_rounded_avg_safety_wit_24.
Parameter proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Parameter proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Parameter proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Parameter proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Parameter proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Parameter proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Parameter proof_of_p103_rounded_avg_entail_wit_7 : p103_rounded_avg_entail_wit_7.
Parameter proof_of_p103_rounded_avg_entail_wit_8 : p103_rounded_avg_entail_wit_8.
Parameter proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Parameter proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
