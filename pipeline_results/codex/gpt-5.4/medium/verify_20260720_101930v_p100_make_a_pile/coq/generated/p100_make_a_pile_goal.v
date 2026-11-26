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

(*----- Function p100_make_a_pile -----*)

Definition p100_make_a_pile_safety_wit_1 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p100_make_a_pile_safety_wit_2 := 
forall (n_pre: Z) (l: (@list Z)) (data: Z) (i: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg data i n_pre )
|--
  “ ((n_pre + (2 * i ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + (2 * i ) )) ”
.

Definition p100_make_a_pile_safety_wit_3 := 
forall (n_pre: Z) (l: (@list Z)) (data: Z) (i: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg data i n_pre )
|--
  “ ((2 * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition p100_make_a_pile_safety_wit_4 := 
forall (n_pre: Z) (l: (@list Z)) (data: Z) (i: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg data i n_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p100_make_a_pile_safety_wit_5 := 
forall (n_pre: Z) (l: (@list Z)) (data: Z) (i: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((n_pre + (2 * i ) )) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p100_make_a_pile_entail_wit_1 := 
forall (n_pre: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ (retval <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg retval_2 0 0 (sublist (0) (0) (l)) )
  **  (IntArray.undef_seg retval_2 0 n_pre )
.

Definition p100_make_a_pile_entail_wit_2 := 
forall (n_pre: Z) (l: (@list Z)) (data: Z) (i: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((n_pre + (2 * i ) )) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) n_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (i + 1 ) n_pre )
.

Definition p100_make_a_pile_return_wit_1 := 
forall (n_pre: Z) (l: (@list Z)) (data_2: Z) (i_2: Z) (out: Z) ,
  “ (i_2 >= n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data_2 0 i_2 (sublist (0) (i_2) (l)) )
  **  (IntArray.undef_seg data_2 i_2 n_pre )
|--
  EX (data: Z) ,
  “ (out <> 0) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < n_pre)) -> ((Znth i l 0) = (n_pre + (2 * i ) ))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.full data n_pre l )
.

Definition p100_make_a_pile_partial_solve_wit_1 := 
forall (n_pre: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  emp
|--
  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  emp
.

Definition p100_make_a_pile_partial_solve_wit_2_pure := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p100_make_a_pile_partial_solve_wit_2_aux := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
.

Definition p100_make_a_pile_partial_solve_wit_2 := p100_make_a_pile_partial_solve_wit_2_pure -> p100_make_a_pile_partial_solve_wit_2_aux.

Definition p100_make_a_pile_partial_solve_wit_3 := 
forall (n_pre: Z) (l: (@list Z)) (data: Z) (i: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg data i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (((3 * n_pre ) - 2 ) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth k l 0) = (n_pre + (2 * k ) ))) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  (IntArray.seg data 0 i (sublist (0) (i) (l)) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p100_make_a_pile_safety_wit_1 : p100_make_a_pile_safety_wit_1.
Axiom proof_of_p100_make_a_pile_safety_wit_2 : p100_make_a_pile_safety_wit_2.
Axiom proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Axiom proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Axiom proof_of_p100_make_a_pile_safety_wit_5 : p100_make_a_pile_safety_wit_5.
Axiom proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Axiom proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Axiom proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_1 : p100_make_a_pile_partial_solve_wit_1.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_2_pure : p100_make_a_pile_partial_solve_wit_2_pure.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_2 : p100_make_a_pile_partial_solve_wit_2.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_3 : p100_make_a_pile_partial_solve_wit_3.

End VC_Correct.
