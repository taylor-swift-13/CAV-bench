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
Require Import p002_truncate_number.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p002_truncate_number -----*)

Definition p002_truncate_number_safety_wit_1 := 
forall (number_pre: fp32) ,
  “ (truncate_number_pre number_pre ) ”
  &&  ((( &( "number" ) )) # Ptr  |-> number_pre)
|--
  “ (fp32_isFinite (fp32_sub (number_pre) ((Z_to_fp32 ((signed_last_nbits (number_pre) (32)))))) ) ”
.

Definition p002_truncate_number_safety_wit_2 := 
forall (number_pre: fp32) ,
  “ (truncate_number_pre number_pre ) ”
  &&  ((( &( "number" ) )) # Ptr  |-> number_pre)
|--
  “ (fp32_isFinite (Z_to_fp32 ((signed_last_nbits (number_pre) (32)))) ) ”
.

Definition p002_truncate_number_return_wit_1 := 
forall (number_pre: fp32) ,
  “ (truncate_number_pre number_pre ) ”
  &&  emp
|--
  “ (truncate_number_spec number_pre (fp32_sub (number_pre) ((Z_to_fp32 ((signed_last_nbits (number_pre) (32)))))) ) ”
  &&  emp
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p002_truncate_number_safety_wit_1 : p002_truncate_number_safety_wit_1.
Axiom proof_of_p002_truncate_number_safety_wit_2 : p002_truncate_number_safety_wit_2.
Axiom proof_of_p002_truncate_number_return_wit_1 : p002_truncate_number_return_wit_1.

End VC_Correct.
