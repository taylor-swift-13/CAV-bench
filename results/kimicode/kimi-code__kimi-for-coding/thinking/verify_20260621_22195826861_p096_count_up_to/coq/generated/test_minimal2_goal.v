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
Require Import p096_count_up_to.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function test_minimal2 -----*)

Definition test_minimal2_safety_wit_1 := 
forall (data_pre: Z) (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full data_pre n_pre nil )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_minimal2_safety_wit_2 := 
forall (data_pre: Z) (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full data_pre n_pre nil )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_minimal2_safety_wit_3 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((n <> (INT_MIN)) \/ ((Znth j output_l 0) <> (-1))) ” 
  &&  “ ((Znth j output_l 0) <> 0) ”
.

Definition test_minimal2_safety_wit_4 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ ((Znth j output_l 0) <= (n ÷ (Znth j output_l 0) )) ” 
  &&  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_minimal2_safety_wit_5 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ ((Znth j output_l 0) <= (n ÷ (Znth j output_l 0) )) ” 
  &&  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition test_minimal2_entail_wit_1 := 
forall (data_pre: Z) (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (IntArray.full data_pre n_pre nil )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ”
  &&  (IntArray.full data_pre n_pre output_l )
.

Definition test_minimal2_entail_wit_2 := 
forall (data: Z) (output_l_2: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ ((Znth j output_l_2 0) <= (n ÷ (Znth j output_l_2 0) )) ” 
  &&  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l_2 )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ”
  &&  (IntArray.full data n output_l )
.

Definition test_minimal2_return_wit_1 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ (j >= n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
|--
  TT && emp 
.

Definition test_minimal2_return_wit_2 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ ((Znth j output_l 0) > (n ÷ (Znth j output_l 0) )) ” 
  &&  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
|--
  TT && emp 
.

Definition test_minimal2_partial_solve_wit_1 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
|--
  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j output_l 0))
  **  (IntArray.missing_i data j 0 n output_l )
.

Definition test_minimal2_partial_solve_wit_2 := 
forall (data: Z) (output_l: (@list Z)) (isp: Z) (n: Z) (j: Z) ,
  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.full data n output_l )
|--
  “ (j < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j output_l 0))
  **  (IntArray.missing_i data j 0 n output_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_test_minimal2_safety_wit_1 : test_minimal2_safety_wit_1.
Axiom proof_of_test_minimal2_safety_wit_2 : test_minimal2_safety_wit_2.
Axiom proof_of_test_minimal2_safety_wit_3 : test_minimal2_safety_wit_3.
Axiom proof_of_test_minimal2_safety_wit_4 : test_minimal2_safety_wit_4.
Axiom proof_of_test_minimal2_safety_wit_5 : test_minimal2_safety_wit_5.
Axiom proof_of_test_minimal2_entail_wit_1 : test_minimal2_entail_wit_1.
Axiom proof_of_test_minimal2_entail_wit_2 : test_minimal2_entail_wit_2.
Axiom proof_of_test_minimal2_return_wit_1 : test_minimal2_return_wit_1.
Axiom proof_of_test_minimal2_return_wit_2 : test_minimal2_return_wit_2.
Axiom proof_of_test_minimal2_partial_solve_wit_1 : test_minimal2_partial_solve_wit_1.
Axiom proof_of_test_minimal2_partial_solve_wit_2 : test_minimal2_partial_solve_wit_2.

End VC_Correct.
