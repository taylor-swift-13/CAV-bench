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
From SimpleC.EE.CAV.verify_20260618_12194618950_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p006_parse_nested_parens.
Require Import string_bridge.
Local Open Scope sac.

Parameter proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Parameter proof_of_p006_parse_nested_parens_entail_wit_2 : p006_parse_nested_parens_entail_wit_2.
Parameter proof_of_p006_parse_nested_parens_entail_wit_3_1 : p006_parse_nested_parens_entail_wit_3_1.
Parameter proof_of_p006_parse_nested_parens_entail_wit_3_2 : p006_parse_nested_parens_entail_wit_3_2.
Parameter proof_of_p006_parse_nested_parens_entail_wit_3_3 : p006_parse_nested_parens_entail_wit_3_3.
Parameter proof_of_p006_parse_nested_parens_entail_wit_3_4 : p006_parse_nested_parens_entail_wit_3_4.
Parameter proof_of_p006_parse_nested_parens_entail_wit_3_5 : p006_parse_nested_parens_entail_wit_3_5.
Parameter proof_of_p006_parse_nested_parens_entail_wit_3_6 : p006_parse_nested_parens_entail_wit_3_6.
Parameter proof_of_p006_parse_nested_parens_entail_wit_4 : p006_parse_nested_parens_entail_wit_4.
Parameter proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Parameter proof_of_p006_parse_nested_parens_return_wit_2 : p006_parse_nested_parens_return_wit_2.
