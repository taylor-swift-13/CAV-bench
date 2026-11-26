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
Require Import p026_remove_duplicates.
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

(*----- Function contains -----*)

Definition contains_safety_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition contains_safety_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ ((Znth i l 0) = x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition contains_safety_wit_3 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ ((Znth i l 0) <> x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition contains_safety_wit_4 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition contains_entail_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ”
  &&  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (0) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
.

Definition contains_entail_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ ((Znth i l 0) <> x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) ((i + 1 )) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
.

Definition contains_return_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
|--
  “ (contains_spec x_pre l 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
.

Definition contains_return_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ ((Znth i l 0) = x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
|--
  “ (contains_spec x_pre l 1 ) ”
  &&  (IntArray.full a_pre n_pre l )
.

Definition contains_partial_solve_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (IntArray.full a_pre n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec x_pre (sublist (0) (i) (l)) 0 ) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l )
.

(*----- Function p026_remove_duplicates -----*)

Definition p026_remove_duplicates_safety_wit_1 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "has1_size" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 numbers_size_pre )
  **  ((( &( "has2" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_2 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "has2_size" ) )) # Int  |->_)
  **  ((( &( "has1_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 numbers_size_pre )
  **  ((( &( "has2" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_3 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "has2_size" ) )) # Int  |-> 0)
  **  ((( &( "has1_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 numbers_size_pre )
  **  ((( &( "has2" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_4 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "has2_size" ) )) # Int  |-> 0)
  **  ((( &( "has1_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 numbers_size_pre )
  **  ((( &( "has2" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_5 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "has2_size" ) )) # Int  |-> 0)
  **  ((( &( "has1_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 numbers_size_pre )
  **  ((( &( "has2" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_6 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "has2_size" ) )) # Int  |-> 0)
  **  ((( &( "has1_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 numbers_size_pre )
  **  ((( &( "has2" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_7 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has1" ) )) # Ptr  |-> has1)
  **  ((( &( "has2" ) )) # Ptr  |-> has2)
  **  ((( &( "has1_size" ) )) # Int  |-> has1_size)
  **  ((( &( "has2_size" ) )) # Int  |-> has2_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has1 i numbers_size_pre )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_8 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  (IntArray.full has1 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has1" ) )) # Ptr  |-> has1)
  **  ((( &( "has2" ) )) # Ptr  |-> has2)
  **  ((( &( "has1_size" ) )) # Int  |-> has1_size)
  **  ((( &( "has2_size" ) )) # Int  |-> has2_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_9 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  (IntArray.full has2 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has2 (i + 1 ) numbers_size_pre )
  **  (IntArray.full has1 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has1" ) )) # Ptr  |-> has1)
  **  ((( &( "has2" ) )) # Ptr  |-> has2)
  **  ((( &( "has1_size" ) )) # Int  |-> has1_size)
  **  ((( &( "has2_size" ) )) # Int  |-> has2_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p026_remove_duplicates_safety_wit_10 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has1" ) )) # Ptr  |-> has1)
  **  ((( &( "has2" ) )) # Ptr  |-> has2)
  **  ((( &( "has1_size" ) )) # Int  |-> has1_size)
  **  ((( &( "has2_size" ) )) # Int  |-> has2_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has1 i numbers_size_pre )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p026_remove_duplicates_safety_wit_11 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (has2_list: (@list Z)) (has1_list: (@list Z)) (output_size: Z) (has2_size: Z) (has1_size: Z) (i: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (0 <= has1_size) ” 
  &&  “ (has1_size <= i) ” 
  &&  “ (0 <= has2_size) ” 
  &&  “ (has2_size <= i) ” 
  &&  “ (output_size = 0) ” 
  &&  “ forall (v: Z) , ((0 < (count_occurrences (v) ((sublist (0) (has1_size) (has1_list))))) -> ((count_occurrences (v) ((sublist (0) (i) (input)))) = 1)) ” 
  &&  “ forall (v_2: Z) , (((count_occurrences (v_2) ((sublist (0) (i) (input)))) = 1) -> (0 < (count_occurrences (v_2) ((sublist (0) (has1_size) (has1_list)))))) ” 
  &&  “ forall (v_3: Z) , ((0 < (count_occurrences (v_3) ((sublist (0) (has2_size) (has2_list))))) -> (2 <= (count_occurrences (v_3) ((sublist (0) (i) (input)))))) ” 
  &&  “ forall (v_4: Z) , ((2 <= (count_occurrences (v_4) ((sublist (0) (i) (input))))) -> (0 < (count_occurrences (v_4) ((sublist (0) (has2_size) (has2_list)))))) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has1" ) )) # Ptr  |-> has1)
  **  ((( &( "has2" ) )) # Ptr  |-> has2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has1_size" ) )) # Int  |-> has1_size)
  **  ((( &( "has2_size" ) )) # Int  |-> has2_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 numbers_size_pre has1_list )
  **  (IntArray.full has2 numbers_size_pre has2_list )
|--
  “ False ”
.

Definition p026_remove_duplicates_safety_wit_12 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (has2_list: (@list Z)) (has1_list: (@list Z)) (output_size: Z) (has2_size: Z) (has1_size: Z) (i: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (0 <= has1_size) ” 
  &&  “ (has1_size <= i) ” 
  &&  “ (0 <= has2_size) ” 
  &&  “ (has2_size <= i) ” 
  &&  “ (output_size = 0) ” 
  &&  “ forall (v: Z) , ((0 < (count_occurrences (v) ((sublist (0) (has1_size) (has1_list))))) -> ((count_occurrences (v) ((sublist (0) (i) (input)))) = 1)) ” 
  &&  “ forall (v_2: Z) , (((count_occurrences (v_2) ((sublist (0) (i) (input)))) = 1) -> (0 < (count_occurrences (v_2) ((sublist (0) (has1_size) (has1_list)))))) ” 
  &&  “ forall (v_3: Z) , ((0 < (count_occurrences (v_3) ((sublist (0) (has2_size) (has2_list))))) -> (2 <= (count_occurrences (v_3) ((sublist (0) (i) (input)))))) ” 
  &&  “ forall (v_4: Z) , ((2 <= (count_occurrences (v_4) ((sublist (0) (i) (input))))) -> (0 < (count_occurrences (v_4) ((sublist (0) (has2_size) (has2_list)))))) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has1" ) )) # Ptr  |-> has1)
  **  ((( &( "has2" ) )) # Ptr  |-> has2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has1_size" ) )) # Int  |-> has1_size)
  **  ((( &( "has2_size" ) )) # Int  |-> has2_size)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 numbers_size_pre has1_list )
  **  (IntArray.full has2 numbers_size_pre has2_list )
|--
  “ False ”
.

Definition p026_remove_duplicates_entail_wit_1 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  (IntArray.undef_full retval_3 numbers_size_pre )
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full retval_2 0 (repeat_Z (0) (0)) )
  **  (IntArray.undef_seg retval_2 0 numbers_size_pre )
  **  (IntArray.full retval_3 0 (repeat_Z (0) (0)) )
  **  (IntArray.undef_seg retval_3 0 numbers_size_pre )
.

Definition p026_remove_duplicates_entail_wit_2 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  (IntArray.full has2 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has2 (i + 1 ) numbers_size_pre )
  **  (IntArray.full has1 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  (IntArray.full has2 (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (IntArray.undef_seg has2 (i + 1 ) numbers_size_pre )
.

Definition p026_remove_duplicates_entail_wit_3 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has1 i numbers_size_pre )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
|--
  EX (has2_list: (@list Z))  (has1_list: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (0 <= has1_size) ” 
  &&  “ (has1_size <= 0) ” 
  &&  “ (0 <= has2_size) ” 
  &&  “ (has2_size <= 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ forall (v: Z) , ((0 < (count_occurrences (v) ((sublist (0) (has1_size) (has1_list))))) -> ((count_occurrences (v) ((sublist (0) (0) (input)))) = 1)) ” 
  &&  “ forall (v_2: Z) , (((count_occurrences (v_2) ((sublist (0) (0) (input)))) = 1) -> (0 < (count_occurrences (v_2) ((sublist (0) (has1_size) (has1_list)))))) ” 
  &&  “ forall (v_3: Z) , ((0 < (count_occurrences (v_3) ((sublist (0) (has2_size) (has2_list))))) -> (2 <= (count_occurrences (v_3) ((sublist (0) (0) (input)))))) ” 
  &&  “ forall (v_4: Z) , ((2 <= (count_occurrences (v_4) ((sublist (0) (0) (input))))) -> (0 < (count_occurrences (v_4) ((sublist (0) (has2_size) (has2_list)))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 numbers_size_pre has1_list )
  **  (IntArray.full has2 numbers_size_pre has2_list )
.

Definition p026_remove_duplicates_partial_solve_wit_1 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre input )
.

Definition p026_remove_duplicates_partial_solve_wit_2_pure := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "has1" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (numbers_size_pre >= 0) ” 
  &&  “ (numbers_size_pre < INT_MAX) ”
.

Definition p026_remove_duplicates_partial_solve_wit_2_aux := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (numbers_size_pre >= 0) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full numbers_pre numbers_size_pre input )
.

Definition p026_remove_duplicates_partial_solve_wit_2 := p026_remove_duplicates_partial_solve_wit_2_pure -> p026_remove_duplicates_partial_solve_wit_2_aux.

Definition p026_remove_duplicates_partial_solve_wit_3_pure := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  ((( &( "has2" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((( &( "has1" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (numbers_size_pre >= 0) ” 
  &&  “ (numbers_size_pre < INT_MAX) ”
.

Definition p026_remove_duplicates_partial_solve_wit_3_aux := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full numbers_pre numbers_size_pre input )
|--
  “ (numbers_size_pre >= 0) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ”
  &&  (IntArray.undef_full retval_2 numbers_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full numbers_pre numbers_size_pre input )
.

Definition p026_remove_duplicates_partial_solve_wit_3 := p026_remove_duplicates_partial_solve_wit_3_pure -> p026_remove_duplicates_partial_solve_wit_3_aux.

Definition p026_remove_duplicates_partial_solve_wit_4 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has1 i numbers_size_pre )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  (((has1 + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has1 i (repeat_Z (0) (i)) )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
.

Definition p026_remove_duplicates_partial_solve_wit_5 := 
forall (numbers_size_pre: Z) (numbers_pre: Z) (input: (@list Z)) (i: Z) (output_size: Z) (has2_size: Z) (has1_size: Z) (has2: Z) (has1: Z) (out: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  (IntArray.full has1 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
  **  (IntArray.undef_seg has2 i numbers_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (numbers_size_pre = (Zlength (input))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has1 <> 0) ” 
  &&  “ (has2 <> 0) ” 
  &&  “ (has1_size = 0) ” 
  &&  “ (has2_size = 0) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ”
  &&  (((has2 + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg has2 (i + 1 ) numbers_size_pre )
  **  (IntArray.full has1 (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (IntArray.undef_seg has1 (i + 1 ) numbers_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full numbers_pre numbers_size_pre input )
  **  (IntArray.full has2 i (repeat_Z (0) (i)) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_contains_safety_wit_1 : contains_safety_wit_1.
Axiom proof_of_contains_safety_wit_2 : contains_safety_wit_2.
Axiom proof_of_contains_safety_wit_3 : contains_safety_wit_3.
Axiom proof_of_contains_safety_wit_4 : contains_safety_wit_4.
Axiom proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Axiom proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Axiom proof_of_contains_return_wit_1 : contains_return_wit_1.
Axiom proof_of_contains_return_wit_2 : contains_return_wit_2.
Axiom proof_of_contains_partial_solve_wit_1 : contains_partial_solve_wit_1.
Axiom proof_of_p026_remove_duplicates_safety_wit_1 : p026_remove_duplicates_safety_wit_1.
Axiom proof_of_p026_remove_duplicates_safety_wit_2 : p026_remove_duplicates_safety_wit_2.
Axiom proof_of_p026_remove_duplicates_safety_wit_3 : p026_remove_duplicates_safety_wit_3.
Axiom proof_of_p026_remove_duplicates_safety_wit_4 : p026_remove_duplicates_safety_wit_4.
Axiom proof_of_p026_remove_duplicates_safety_wit_5 : p026_remove_duplicates_safety_wit_5.
Axiom proof_of_p026_remove_duplicates_safety_wit_6 : p026_remove_duplicates_safety_wit_6.
Axiom proof_of_p026_remove_duplicates_safety_wit_7 : p026_remove_duplicates_safety_wit_7.
Axiom proof_of_p026_remove_duplicates_safety_wit_8 : p026_remove_duplicates_safety_wit_8.
Axiom proof_of_p026_remove_duplicates_safety_wit_9 : p026_remove_duplicates_safety_wit_9.
Axiom proof_of_p026_remove_duplicates_safety_wit_10 : p026_remove_duplicates_safety_wit_10.
Axiom proof_of_p026_remove_duplicates_safety_wit_11 : p026_remove_duplicates_safety_wit_11.
Axiom proof_of_p026_remove_duplicates_safety_wit_12 : p026_remove_duplicates_safety_wit_12.
Axiom proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Axiom proof_of_p026_remove_duplicates_entail_wit_2 : p026_remove_duplicates_entail_wit_2.
Axiom proof_of_p026_remove_duplicates_entail_wit_3 : p026_remove_duplicates_entail_wit_3.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_1 : p026_remove_duplicates_partial_solve_wit_1.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_2_pure : p026_remove_duplicates_partial_solve_wit_2_pure.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_2 : p026_remove_duplicates_partial_solve_wit_2.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_3_pure : p026_remove_duplicates_partial_solve_wit_3_pure.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_3 : p026_remove_duplicates_partial_solve_wit_3.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_4 : p026_remove_duplicates_partial_solve_wit_4.
Axiom proof_of_p026_remove_duplicates_partial_solve_wit_5 : p026_remove_duplicates_partial_solve_wit_5.

End VC_Correct.
