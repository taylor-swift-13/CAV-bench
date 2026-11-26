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
Require Import p025_factorize.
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

(*----- Function p025_factorize -----*)

Definition p025_factorize_safety_wit_1 := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p025_factorize_safety_wit_2 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p025_factorize_safety_wit_3 := 
forall (n_pre: Z) (data_inv: Z) (i: Z) (n: Z) (factors_done: (@list Z)) (size_inv: Z) (out_inv: Z) ,
  “ (out_inv <> 0) ” 
  &&  “ (size_inv = (Zlength (factors_done))) ” 
  &&  “ (0 <= size_inv) ” 
  &&  “ (size_inv < n_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (((list_product (factors_done)) * n ) = n_pre) ” 
  &&  “ (nondecreasing factors_done ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (factors_done)))) -> (prime_Z (Znth k factors_done 0) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (factors_done)))) -> ((Znth k_2 factors_done 0) <= n)) ” 
  &&  “ forall (d: Z) , ((((2 <= d) /\ (d < i)) /\ (divides d n )) -> (0 = 1)) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_inv)
  **  ((( &( "data" ) )) # Ptr  |-> data_inv)
  **  ((&((out_inv)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_inv)
  **  ((&((out_inv)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_inv)
  **  (IntArray.seg data_inv 0 size_inv factors_done )
  **  (IntArray.undef_seg data_inv size_inv n_pre )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_4 := 
forall (n_pre: Z) (data_inv: Z) (i: Z) (n: Z) (factors_done: (@list Z)) (size_inv: Z) (out_inv: Z) ,
  “ (i > (n ÷ i )) ” 
  &&  “ (out_inv <> 0) ” 
  &&  “ (size_inv = (Zlength (factors_done))) ” 
  &&  “ (0 <= size_inv) ” 
  &&  “ (size_inv < n_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (((list_product (factors_done)) * n ) = n_pre) ” 
  &&  “ (nondecreasing factors_done ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (factors_done)))) -> (prime_Z (Znth k factors_done 0) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (factors_done)))) -> ((Znth k_2 factors_done 0) <= n)) ” 
  &&  “ forall (d: Z) , ((((2 <= d) /\ (d < i)) /\ (divides d n )) -> (0 = 1)) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_inv)
  **  ((( &( "data" ) )) # Ptr  |-> data_inv)
  **  ((&((out_inv)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_inv)
  **  ((&((out_inv)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_inv)
  **  (IntArray.seg data_inv 0 size_inv factors_done )
  **  (IntArray.undef_seg data_inv size_inv n_pre )
|--
  “ False ”
.

Definition p025_factorize_safety_wit_5 := 
forall (n_pre: Z) (data_inv: Z) (i: Z) (n: Z) (factors_done: (@list Z)) (size_inv: Z) (out_inv: Z) ,
  “ (i <= (n ÷ i )) ” 
  &&  “ (out_inv <> 0) ” 
  &&  “ (size_inv = (Zlength (factors_done))) ” 
  &&  “ (0 <= size_inv) ” 
  &&  “ (size_inv < n_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (((list_product (factors_done)) * n ) = n_pre) ” 
  &&  “ (nondecreasing factors_done ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (factors_done)))) -> (prime_Z (Znth k factors_done 0) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (factors_done)))) -> ((Znth k_2 factors_done 0) <= n)) ” 
  &&  “ forall (d: Z) , ((((2 <= d) /\ (d < i)) /\ (divides d n )) -> (0 = 1)) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_inv)
  **  ((( &( "data" ) )) # Ptr  |-> data_inv)
  **  ((&((out_inv)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_inv)
  **  ((&((out_inv)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_inv)
  **  (IntArray.seg data_inv 0 size_inv factors_done )
  **  (IntArray.undef_seg data_inv size_inv n_pre )
|--
  “ False ”
.

Definition p025_factorize_entail_wit_1 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (factors_done: (@list Z))  (size_inv: Z) ,
  “ (retval <> 0) ” 
  &&  “ (size_inv = (Zlength (factors_done))) ” 
  &&  “ (0 <= size_inv) ” 
  &&  “ (size_inv < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= n_pre) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= (n_pre + 1 )) ” 
  &&  “ (((list_product (factors_done)) * n_pre ) = n_pre) ” 
  &&  “ (nondecreasing factors_done ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (factors_done)))) -> (prime_Z (Znth k factors_done 0) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (factors_done)))) -> ((Znth k_2 factors_done 0) <= n_pre)) ” 
  &&  “ forall (d: Z) , ((((2 <= d) /\ (d < 2)) /\ (divides d n_pre )) -> (0 = 1)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_inv)
  **  (IntArray.seg retval_2 0 size_inv factors_done )
  **  (IntArray.undef_seg retval_2 size_inv n_pre )
.

Definition p025_factorize_partial_solve_wit_1 := 
forall (n_pre: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  emp
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  emp
.

Definition p025_factorize_partial_solve_wit_2_pure := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p025_factorize_partial_solve_wit_2_aux := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p025_factorize_partial_solve_wit_2 := p025_factorize_partial_solve_wit_2_pure -> p025_factorize_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p025_factorize_safety_wit_1 : p025_factorize_safety_wit_1.
Axiom proof_of_p025_factorize_safety_wit_2 : p025_factorize_safety_wit_2.
Axiom proof_of_p025_factorize_safety_wit_3 : p025_factorize_safety_wit_3.
Axiom proof_of_p025_factorize_safety_wit_4 : p025_factorize_safety_wit_4.
Axiom proof_of_p025_factorize_safety_wit_5 : p025_factorize_safety_wit_5.
Axiom proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Axiom proof_of_p025_factorize_partial_solve_wit_1 : p025_factorize_partial_solve_wit_1.
Axiom proof_of_p025_factorize_partial_solve_wit_2_pure : p025_factorize_partial_solve_wit_2_pure.
Axiom proof_of_p025_factorize_partial_solve_wit_2 : p025_factorize_partial_solve_wit_2.

End VC_Correct.
