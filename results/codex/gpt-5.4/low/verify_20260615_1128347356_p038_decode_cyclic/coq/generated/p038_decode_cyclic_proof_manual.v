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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p038_decode_cyclic.
Require Import string_bridge.
From SimpleC.EE.CAV.verify_20260615_1128347356_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

Local Open Scope sac.

Parameter proof_of_p038_decode_cyclic_safety_wit_3 :
  p038_decode_cyclic_safety_wit_3.

Parameter proof_of_p038_decode_cyclic_entail_wit_1 :
  p038_decode_cyclic_entail_wit_1.

Parameter proof_of_p038_decode_cyclic_entail_wit_2 :
  p038_decode_cyclic_entail_wit_2.

Parameter proof_of_p038_decode_cyclic_entail_wit_3 :
  p038_decode_cyclic_entail_wit_3.

Parameter proof_of_p038_decode_cyclic_entail_wit_4_1 :
  p038_decode_cyclic_entail_wit_4_1.

Parameter proof_of_p038_decode_cyclic_entail_wit_4_2 :
  p038_decode_cyclic_entail_wit_4_2.

Parameter proof_of_p038_decode_cyclic_entail_wit_4_3 :
  p038_decode_cyclic_entail_wit_4_3.

Parameter proof_of_p038_decode_cyclic_return_wit_1 :
  p038_decode_cyclic_return_wit_1.
