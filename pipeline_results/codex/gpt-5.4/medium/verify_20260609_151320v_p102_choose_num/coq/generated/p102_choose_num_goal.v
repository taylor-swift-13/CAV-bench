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

(*----- Function p102_choose_num -----*)

Definition p102_choose_num_safety_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre < x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p102_choose_num_safety_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre < x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_3 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ ((y_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p102_choose_num_safety_wit_4 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p102_choose_num_safety_wit_5 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_6 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p102_choose_num_safety_wit_7 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_8 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ ((y_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p102_choose_num_safety_wit_9 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ ((y_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p102_choose_num_safety_wit_10 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p102_choose_num_safety_wit_11 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p102_choose_num_safety_wit_12 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_13 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_safety_wit_14 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ False ”
.

Definition p102_choose_num_safety_wit_15 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ ((y_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y_pre - 1 )) ”
.

Definition p102_choose_num_safety_wit_16 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p102_choose_num_return_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  emp
|--
  (“ (x0 <= y_pre) ” 
  &&  “ (y_pre <= y0) ” 
  &&  “ ((y_pre % ( 2 ) ) = 0) ” 
  &&  “ (y0 < (y_pre + 2 )) ”
  &&  emp)
  ||
  (“ (y_pre = (-1)) ” 
  &&  “ forall (k: Z) , (((x0 <= k) /\ (k <= y0)) -> ((k % ( 2 ) ) <> 0)) ”
  &&  emp)
.

Definition p102_choose_num_return_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) <> 1) ” 
  &&  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  emp
|--
  (“ (x0 <= y_pre) ” 
  &&  “ (y_pre <= y0) ” 
  &&  “ ((y_pre % ( 2 ) ) = 0) ” 
  &&  “ (y0 < (y_pre + 2 )) ”
  &&  emp)
  ||
  (“ (y_pre = (-1)) ” 
  &&  “ forall (k: Z) , (((x0 <= k) /\ (k <= y0)) -> ((k % ( 2 ) ) <> 0)) ”
  &&  emp)
.

Definition p102_choose_num_return_wit_3 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ (y_pre <> x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  emp
|--
  (“ (x0 <= (y_pre - 1 )) ” 
  &&  “ ((y_pre - 1 ) <= y0) ” 
  &&  “ (((y_pre - 1 ) % ( 2 ) ) = 0) ” 
  &&  “ (y0 < ((y_pre - 1 ) + 2 )) ”
  &&  emp)
  ||
  (“ ((y_pre - 1 ) = (-1)) ” 
  &&  “ forall (k: Z) , (((x0 <= k) /\ (k <= y0)) -> ((k % ( 2 ) ) <> 0)) ”
  &&  emp)
.

Definition p102_choose_num_return_wit_4 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ ((y_pre % ( 2 ) ) = 1) ” 
  &&  “ (y_pre = x_pre) ” 
  &&  “ (y_pre >= x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  emp
|--
  (“ (x0 <= (-1)) ” 
  &&  “ ((-1) <= y0) ” 
  &&  “ (((-1) % ( 2 ) ) = 0) ” 
  &&  “ (y0 < ((-1) + 2 )) ”
  &&  emp)
  ||
  (“ ((-1) = (-1)) ” 
  &&  “ forall (k: Z) , (((x0 <= k) /\ (k <= y0)) -> ((k % ( 2 ) ) <> 0)) ”
  &&  emp)
.

Definition p102_choose_num_return_wit_5 := 
forall (y_pre: Z) (x_pre: Z) (y0: Z) (x0: Z) ,
  “ (y_pre < x_pre) ” 
  &&  “ (x_pre = x0) ” 
  &&  “ (y_pre = y0) ” 
  &&  “ (0 < x0) ” 
  &&  “ (x0 <= INT_MAX) ” 
  &&  “ (0 < y0) ” 
  &&  “ (y0 <= INT_MAX) ”
  &&  emp
|--
  (“ (x0 <= (-1)) ” 
  &&  “ ((-1) <= y0) ” 
  &&  “ (((-1) % ( 2 ) ) = 0) ” 
  &&  “ (y0 < ((-1) + 2 )) ”
  &&  emp)
  ||
  (“ ((-1) = (-1)) ” 
  &&  “ forall (k: Z) , (((x0 <= k) /\ (k <= y0)) -> ((k % ( 2 ) ) <> 0)) ”
  &&  emp)
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p102_choose_num_safety_wit_1 : p102_choose_num_safety_wit_1.
Axiom proof_of_p102_choose_num_safety_wit_2 : p102_choose_num_safety_wit_2.
Axiom proof_of_p102_choose_num_safety_wit_3 : p102_choose_num_safety_wit_3.
Axiom proof_of_p102_choose_num_safety_wit_4 : p102_choose_num_safety_wit_4.
Axiom proof_of_p102_choose_num_safety_wit_5 : p102_choose_num_safety_wit_5.
Axiom proof_of_p102_choose_num_safety_wit_6 : p102_choose_num_safety_wit_6.
Axiom proof_of_p102_choose_num_safety_wit_7 : p102_choose_num_safety_wit_7.
Axiom proof_of_p102_choose_num_safety_wit_8 : p102_choose_num_safety_wit_8.
Axiom proof_of_p102_choose_num_safety_wit_9 : p102_choose_num_safety_wit_9.
Axiom proof_of_p102_choose_num_safety_wit_10 : p102_choose_num_safety_wit_10.
Axiom proof_of_p102_choose_num_safety_wit_11 : p102_choose_num_safety_wit_11.
Axiom proof_of_p102_choose_num_safety_wit_12 : p102_choose_num_safety_wit_12.
Axiom proof_of_p102_choose_num_safety_wit_13 : p102_choose_num_safety_wit_13.
Axiom proof_of_p102_choose_num_safety_wit_14 : p102_choose_num_safety_wit_14.
Axiom proof_of_p102_choose_num_safety_wit_15 : p102_choose_num_safety_wit_15.
Axiom proof_of_p102_choose_num_safety_wit_16 : p102_choose_num_safety_wit_16.
Axiom proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Axiom proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Axiom proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Axiom proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Axiom proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.

End VC_Correct.
