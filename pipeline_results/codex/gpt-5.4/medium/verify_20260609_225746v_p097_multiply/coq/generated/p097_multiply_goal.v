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
Require Import p097_multiply.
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

(*----- Function p097_multiply -----*)

Definition p097_multiply_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (he_abs_spec b_pre retval_2 ) ” 
  &&  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (((retval % ( 10 ) ) * (retval_2 % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((retval % ( 10 ) ) * (retval_2 % ( 10 ) ) )) ”
.

Definition p097_multiply_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (retval_2: Z) (retval: Z) ,
  “ (he_abs_spec b_pre retval ) ” 
  &&  “ (he_abs_spec a_pre retval_2 ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ ((retval <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p097_multiply_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) ,
  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ ((retval <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p097_multiply_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) ,
  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p097_multiply_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (he_abs_spec b_pre retval_2 ) ” 
  &&  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p097_multiply_return_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (he_abs_spec b_pre retval_2 ) ” 
  &&  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  emp
|--
  “ (problem_97_spec a_pre b_pre ((retval % ( 10 ) ) * (retval_2 % ( 10 ) ) ) ) ”
  &&  emp
.

Definition p097_multiply_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) ,
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ”
.

Definition p097_multiply_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) ,
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  emp
|--
  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  emp
.

Definition p097_multiply_partial_solve_wit_1 := p097_multiply_partial_solve_wit_1_pure -> p097_multiply_partial_solve_wit_1_aux.

Definition p097_multiply_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) ,
  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
.

Definition p097_multiply_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) ,
  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  emp
|--
  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ” 
  &&  “ (he_abs_spec a_pre retval ) ” 
  &&  “ (INT_MIN < a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  emp
.

Definition p097_multiply_partial_solve_wit_2 := p097_multiply_partial_solve_wit_2_pure -> p097_multiply_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p097_multiply_safety_wit_1 : p097_multiply_safety_wit_1.
Axiom proof_of_p097_multiply_safety_wit_2 : p097_multiply_safety_wit_2.
Axiom proof_of_p097_multiply_safety_wit_3 : p097_multiply_safety_wit_3.
Axiom proof_of_p097_multiply_safety_wit_4 : p097_multiply_safety_wit_4.
Axiom proof_of_p097_multiply_safety_wit_5 : p097_multiply_safety_wit_5.
Axiom proof_of_p097_multiply_return_wit_1 : p097_multiply_return_wit_1.
Axiom proof_of_p097_multiply_partial_solve_wit_1_pure : p097_multiply_partial_solve_wit_1_pure.
Axiom proof_of_p097_multiply_partial_solve_wit_1 : p097_multiply_partial_solve_wit_1.
Axiom proof_of_p097_multiply_partial_solve_wit_2_pure : p097_multiply_partial_solve_wit_2_pure.
Axiom proof_of_p097_multiply_partial_solve_wit_2 : p097_multiply_partial_solve_wit_2.

End VC_Correct.
