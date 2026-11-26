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
Require Import p003_below_zero.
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

(*----- Function p003_below_zero -----*)

Definition p003_below_zero_safety_wit_1 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= operations_size_pre) ” 
  &&  “ (operations_size_pre < INT_MAX) ” 
  &&  “ (operations_size_pre = (Zlength (input_l))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p003_below_zero_safety_wit_2 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= operations_size_pre) ” 
  &&  “ (operations_size_pre < INT_MAX) ” 
  &&  “ (operations_size_pre = (Zlength (input_l))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p003_below_zero_safety_wit_3 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) ,
  “ (i < operations_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) (i))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
  **  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
|--
  “ ((num + (Znth i input_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + (Znth i input_l 0) )) ”
.

Definition p003_below_zero_safety_wit_4 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p003_below_zero_safety_wit_5 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) ,
  “ (num < 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p003_below_zero_safety_wit_6 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p003_below_zero_safety_wit_7 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) ,
  “ (i >= operations_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) (i))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  ((( &( "operations" ) )) # Ptr  |-> operations_pre)
  **  ((( &( "operations_size" ) )) # Int  |-> operations_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p003_below_zero_entail_wit_1 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= operations_size_pre) ” 
  &&  “ (operations_size_pre < INT_MAX) ” 
  &&  “ (operations_size_pre = (Zlength (input_l))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= operations_size_pre) ” 
  &&  “ (0 = (prefix_sum (input_l) (0))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
.

Definition p003_below_zero_entail_wit_2 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) ,
  “ (i < operations_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) (i))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (0 <= (prefix_sum (input_l) ((k_2 + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ ((num + (Znth i input_l 0) ) = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
.

Definition p003_below_zero_entail_wit_3 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) ,
  “ (num >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (0 <= (prefix_sum (input_l) ((k_2 + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
.

Definition p003_below_zero_entail_wit_4 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> (0 <= (prefix_sum (input_l) ((k_2 + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
.

Definition p003_below_zero_return_wit_1 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) ,
  “ (i >= operations_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) (i))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  (“ (0 = 0) ” 
  &&  “ (problem_3_spec input_l false ) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l ))
  ||
  (“ (0 = 1) ” 
  &&  “ (problem_3_spec input_l true ) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l ))
.

Definition p003_below_zero_return_wit_2 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) ,
  “ (num < 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) ((i + 1 )))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  (“ (1 = 0) ” 
  &&  “ (problem_3_spec input_l false ) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l ))
  ||
  (“ (1 = 1) ” 
  &&  “ (problem_3_spec input_l true ) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l ))
.

Definition p003_below_zero_partial_solve_wit_1 := 
forall (operations_size_pre: Z) (operations_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) ,
  “ (i < operations_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) (i))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (IntArray.full operations_pre operations_size_pre input_l )
|--
  “ (i < operations_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= operations_size_pre) ” 
  &&  “ (num = (prefix_sum (input_l) (i))) ” 
  &&  “ (below_zero_prefix_safe input_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (0 <= (prefix_sum (input_l) ((k + 1 ))))) ”
  &&  (((operations_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i operations_pre i 0 operations_size_pre input_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p003_below_zero_safety_wit_1 : p003_below_zero_safety_wit_1.
Axiom proof_of_p003_below_zero_safety_wit_2 : p003_below_zero_safety_wit_2.
Axiom proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Axiom proof_of_p003_below_zero_safety_wit_4 : p003_below_zero_safety_wit_4.
Axiom proof_of_p003_below_zero_safety_wit_5 : p003_below_zero_safety_wit_5.
Axiom proof_of_p003_below_zero_safety_wit_6 : p003_below_zero_safety_wit_6.
Axiom proof_of_p003_below_zero_safety_wit_7 : p003_below_zero_safety_wit_7.
Axiom proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Axiom proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Axiom proof_of_p003_below_zero_entail_wit_3 : p003_below_zero_entail_wit_3.
Axiom proof_of_p003_below_zero_entail_wit_4 : p003_below_zero_entail_wit_4.
Axiom proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Axiom proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Axiom proof_of_p003_below_zero_partial_solve_wit_1 : p003_below_zero_partial_solve_wit_1.

End VC_Correct.
