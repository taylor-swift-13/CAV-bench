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
Require Import p008_sum_product.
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

(*----- Function p008_sum_product -----*)

Definition p008_sum_product_safety_wit_1 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p008_sum_product_safety_wit_2 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  ((( &( "product" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p008_sum_product_safety_wit_3 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "product" ) )) # Int  |-> 1)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p008_sum_product_safety_wit_4 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  (IntArray.undef_full retval 2 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "product" ) )) # Int  |-> 1)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p008_sum_product_safety_wit_5 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "product" ) )) # Int  |-> product)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 2 )
|--
  “ ((sum + (Znth i l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (Znth i l 0) )) ”
.

Definition p008_sum_product_safety_wit_6 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth i l 0) ))
  **  ((( &( "product" ) )) # Int  |-> product)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 2 )
|--
  “ ((product * (Znth i l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (product * (Znth i l 0) )) ”
.

Definition p008_sum_product_safety_wit_7 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth i l 0) ))
  **  ((( &( "product" ) )) # Int  |-> (product * (Znth i l 0) ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out 2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p008_sum_product_safety_wit_8 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "product" ) )) # Int  |-> product)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p008_sum_product_safety_wit_9 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (0 * sizeof(INT) ) )) # Int  |-> sum)
  **  (IntArray.undef_seg out 1 2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "product" ) )) # Int  |-> product)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p008_sum_product_entail_wit_1 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  (IntArray.undef_full retval 2 )
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (0 = (sum_list ((sublist (0) (0) (l))))) ” 
  &&  “ (1 = (product_list ((sublist (0) (0) (l))))) ” 
  &&  “ (retval <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full retval 2 )
.

Definition p008_sum_product_entail_wit_2 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ ((sum + (Znth i l 0) ) = (sum_list ((sublist (0) ((i + 1 )) (l))))) ” 
  &&  “ ((product * (Znth i l 0) ) = (product_list ((sublist (0) ((i + 1 )) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
.

Definition p008_sum_product_return_wit_1 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (1 * sizeof(INT) ) )) # Int  |-> product)
  **  (((out + (0 * sizeof(INT) ) )) # Int  |-> sum)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.full out 2 (cons ((sum_list (l))) ((cons ((product_list (l))) (nil)))) )
.

Definition p008_sum_product_partial_solve_wit_1_pure := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "product" ) )) # Int  |-> 1)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p008_sum_product_partial_solve_wit_1_aux := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
.

Definition p008_sum_product_partial_solve_wit_1 := p008_sum_product_partial_solve_wit_1_pure -> p008_sum_product_partial_solve_wit_1_aux.

Definition p008_sum_product_partial_solve_wit_2 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
.

Definition p008_sum_product_partial_solve_wit_3 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
.

Definition p008_sum_product_partial_solve_wit_4 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out 2 )
|--
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (0 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out 1 2 )
  **  (IntArray.full numbers_pre numbers_size_pre l )
.

Definition p008_sum_product_partial_solve_wit_5 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (out: Z) (product: Z) (sum: Z) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (0 * sizeof(INT) ) )) # Int  |-> sum)
  **  (IntArray.undef_seg out 1 2 )
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (list_int_range l ) ” 
  &&  “ (prefix_sum_product_int_range l ) ” 
  &&  “ (sum = (sum_list ((sublist (0) (i) (l))))) ” 
  &&  “ (product = (product_list ((sublist (0) (i) (l))))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (1 * sizeof(INT) ) )) # Int  |->_)
  **  (((out + (0 * sizeof(INT) ) )) # Int  |-> sum)
  **  (IntArray.full numbers_pre numbers_size_pre l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p008_sum_product_safety_wit_1 : p008_sum_product_safety_wit_1.
Axiom proof_of_p008_sum_product_safety_wit_2 : p008_sum_product_safety_wit_2.
Axiom proof_of_p008_sum_product_safety_wit_3 : p008_sum_product_safety_wit_3.
Axiom proof_of_p008_sum_product_safety_wit_4 : p008_sum_product_safety_wit_4.
Axiom proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Axiom proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Axiom proof_of_p008_sum_product_safety_wit_7 : p008_sum_product_safety_wit_7.
Axiom proof_of_p008_sum_product_safety_wit_8 : p008_sum_product_safety_wit_8.
Axiom proof_of_p008_sum_product_safety_wit_9 : p008_sum_product_safety_wit_9.
Axiom proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Axiom proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Axiom proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Axiom proof_of_p008_sum_product_partial_solve_wit_1_pure : p008_sum_product_partial_solve_wit_1_pure.
Axiom proof_of_p008_sum_product_partial_solve_wit_1 : p008_sum_product_partial_solve_wit_1.
Axiom proof_of_p008_sum_product_partial_solve_wit_2 : p008_sum_product_partial_solve_wit_2.
Axiom proof_of_p008_sum_product_partial_solve_wit_3 : p008_sum_product_partial_solve_wit_3.
Axiom proof_of_p008_sum_product_partial_solve_wit_4 : p008_sum_product_partial_solve_wit_4.
Axiom proof_of_p008_sum_product_partial_solve_wit_5 : p008_sum_product_partial_solve_wit_5.

End VC_Correct.
