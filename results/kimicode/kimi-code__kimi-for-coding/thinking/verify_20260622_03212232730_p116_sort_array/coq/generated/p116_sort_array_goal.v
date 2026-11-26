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
Require Import p116_sort_array.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function abs -----*)

Definition abs_safety_wit_1 := 
forall (x_pre: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 := 
forall (x_pre: Z) ,
  “ (x_pre < 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (x_pre <> (INT_MIN)) ”
.

Definition abs_return_wit_1 := 
forall (x_pre: Z) ,
  “ (x_pre >= 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  emp
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
.

Definition abs_return_wit_2 := 
forall (x_pre: Z) ,
  “ (x_pre < 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  emp
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
.

(*----- Function p116_sort_array -----*)

Definition p116_sort_array_safety_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "bin" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "bin" ) )) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (l: (@list Z)) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval_2 arr_size_pre l )
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "bin" ) )) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (l: (@list Z)) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval_2 arr_size_pre l )
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "bin" ) )) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ False ”
.

Definition p116_sort_array_safety_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (l: (@list Z)) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval_2 arr_size_pre l )
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "bin" ) )) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (output_l: (@list Z)) (cur_l: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l ) ” 
  &&  “ ((sublist (0) (i) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (i) ((Znth i input_l 0)) (cur_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full retval arr_size_pre l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full retval arr_size_pre l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ False ”
.

Definition p116_sort_array_safety_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full retval arr_size_pre l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  (IntArray.full retval arr_size_pre l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  (IntArray.full retval arr_size_pre l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (output_l: (@list Z)) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i output_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (x: Z) (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (x: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((b + (n % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b + (n % ( 2 ) ) )) ”
.

Definition p116_sort_array_safety_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (x: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p116_sort_array_safety_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (x: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p116_sort_array_safety_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (x: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> (b + (n % ( 2 ) ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p116_sort_array_safety_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (x: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> (b + (n % ( 2 ) ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p116_sort_array_safety_wit_19 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (cur_scores: (@list Z)) (score_prefix: (@list Z)) (x: Z) (i: Z) (b: Z) (n: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_result_116 x b ) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (i) (b) (cur_scores)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_20 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (output_l: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_21 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 i input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_22 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_23 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_24 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_25 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_26 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_27 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_28 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_29 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_30 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_31 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_32 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_33 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_34 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_35 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_output 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_36 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_37 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_38 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_39 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_40 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_41 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_42 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_43 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_44 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ (j >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_45 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) <> (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_46 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) >= (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_47 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_scores 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_48 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_scores 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_scores 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_entail_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (l: (@list Z)) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  (IntArray.full retval_2 arr_size_pre l )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (output_l: (@list Z))  (cur_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 0 input_l output_l ) ” 
  &&  “ ((sublist (0) (0) (cur_l)) = output_l) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (IntArray.full retval_2 arr_size_pre cur_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (output_l_2: (@list Z)) (cur_l_2: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l_2)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l_2 ) ” 
  &&  “ ((sublist (0) (i) (cur_l_2)) = output_l_2) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (i) ((Znth i input_l 0)) (cur_l_2)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (output_l: (@list Z))  (cur_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 (i + 1 ) input_l output_l ) ” 
  &&  “ ((sublist (0) ((i + 1 )) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre cur_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (output_l: (@list Z)) (cur_l: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l ) ” 
  &&  “ ((sublist (0) (i) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre cur_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (copy_l: (@list Z)) ,
  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full retval arr_size_pre l )
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (score_prefix: (@list Z))  (cur_scores: (@list Z))  (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 0 input_l score_prefix ) ” 
  &&  “ ((sublist (0) (0) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 31) ” 
  &&  “ (0 = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full retval arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix_2: (@list Z)) (cur_scores_2: (@list Z)) (output_l: (@list Z)) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i output_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix_2 ) ” 
  &&  “ ((sublist (0) (i) (cur_scores_2)) = score_prefix_2) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (score_prefix: (@list Z))  (cur_scores: (@list Z))  (x: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x retval 0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix_2: (@list Z)) (cur_scores_2: (@list Z)) (x_2: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x_2 = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix_2 ) ” 
  &&  “ ((sublist (0) (i) (cur_scores_2)) = score_prefix_2) ” 
  &&  “ (bit_count_state_116 x_2 n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (score_prefix: (@list Z))  (cur_scores: (@list Z))  (x: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_state_116 x (n ÷ 2 ) (b + (n % ( 2 ) ) ) ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix_2: (@list Z)) (cur_scores_2: (@list Z)) (x_2: Z) (i: Z) ,
  “ (n <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x_2 = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix_2 ) ” 
  &&  “ ((sublist (0) (i) (cur_scores_2)) = score_prefix_2) ” 
  &&  “ (bit_count_state_116 x_2 n b ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (score_prefix: (@list Z))  (cur_scores: (@list Z))  (x: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_result_116 x b ) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (cur_scores_2: (@list Z)) (score_prefix_2: (@list Z)) (x: Z) (i: Z) (b: Z) (n: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix_2 ) ” 
  &&  “ ((sublist (0) (i) (cur_scores_2)) = score_prefix_2) ” 
  &&  “ (bit_count_result_116 x b ) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (i) (b) (cur_scores_2)) )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (score_prefix: (@list Z))  (cur_scores: (@list Z))  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 (i + 1 ) input_l score_prefix ) ” 
  &&  “ ((sublist (0) ((i + 1 )) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores_2: (@list Z)) (output_l: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores_2)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 0 input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores_2: (@list Z)) (cur_output_2: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 i input_l cur_output_2 cur_scores_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output_2 )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i 1 input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores_2: (@list Z)) (cur_output_2: (@list Z)) (j: Z) (i: Z) ,
  “ (j >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output_2 cur_scores_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output_2 )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 (i + 1 ) input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_12_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores_2: (@list Z)) (cur_output_2: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores_2 0) < (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output_2 cur_scores_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_scores_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_scores_2 0)) (cur_scores_2)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output_2 0)) (cur_output_2)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= (Znth j cur_scores_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_12_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores_2: (@list Z)) (cur_output_2: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output_2 0) < (Znth (j - 1 ) cur_output_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) = (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) >= (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output_2 cur_scores_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_scores_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_scores_2 0)) (cur_scores_2)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output_2 0)) (cur_output_2)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= (Znth j cur_scores_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_12_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores_2: (@list Z)) (cur_output_2: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output_2 0) >= (Znth (j - 1 ) cur_output_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) = (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) >= (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output_2 cur_scores_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output_2 )
  **  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_12_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores_2: (@list Z)) (cur_output_2: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores_2 0) <> (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ ((Znth j cur_scores_2 0) >= (Znth (j - 1 ) cur_scores_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores_2)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output_2 cur_scores_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores_2 )
  **  (IntArray.full data arr_size_pre cur_output_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (cur_scores: (@list Z))  (cur_output: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_entail_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 i input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (n: Z)  (b: Z)  (output_l: (@list Z)) ,
  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (output_l)) = arr_size_pre) ” 
  &&  “ (problem_116_spec input_l output_l ) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ”
  &&  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_return_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (arr_size: Z) (i: Z) (b: Z) (n: Z) (m: Z) (out: Z) (data_2: Z) (bin: Z) (arr: Z) ,
  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ ((Zlength (output_l_2)) = arr_size) ” 
  &&  “ (problem_116_spec input_l output_l_2 ) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (bin <> 0) ”
  &&  (IntArray.full data_2 arr_size output_l_2 )
  **  (IntArray.full arr arr_size input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = arr_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_116_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data output_size output_l )
.

Definition p116_sort_array_partial_solve_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_2_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "bin" ) )) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition p116_sort_array_partial_solve_wit_2_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_2 := p116_sort_array_partial_solve_wit_2_pure -> p116_sort_array_partial_solve_wit_2_aux.

Definition p116_sort_array_partial_solve_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (output_l: (@list Z)) (cur_l: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l ) ” 
  &&  “ ((sublist (0) (i) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre cur_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l ) ” 
  &&  “ ((sublist (0) (i) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre cur_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (output_l: (@list Z)) (cur_l: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l ) ” 
  &&  “ ((sublist (0) (i) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre cur_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_l)) = arr_size_pre) ” 
  &&  “ (sort_copy_prefix_116 i input_l output_l ) ” 
  &&  “ ((sublist (0) (i) (cur_l)) = output_l) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data i 0 arr_size_pre cur_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_5_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre >= 0) ”
.

Definition p116_sort_array_partial_solve_wit_5_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (copy_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (sort_copy_prefix_116 arr_size_pre input_l copy_l ) ” 
  &&  “ (copy_l = input_l) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre copy_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_5 := p116_sort_array_partial_solve_wit_5_pure -> p116_sort_array_partial_solve_wit_5_aux.

Definition p116_sort_array_partial_solve_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (output_l: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |-> (Znth i output_l 0))
  **  (IntArray.missing_i data i 0 arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_7_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (output_l: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> (Znth i output_l 0))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth i output_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i output_l 0)) ”
.

Definition p116_sort_array_partial_solve_wit_7_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (b: Z) (score_prefix: (@list Z)) (cur_scores: (@list Z)) (output_l: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth i output_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i output_l 0)) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = input_l) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= 31) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre output_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_7 := p116_sort_array_partial_solve_wit_7_pure -> p116_sort_array_partial_solve_wit_7_aux.

Definition p116_sort_array_partial_solve_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (cur_scores: (@list Z)) (score_prefix: (@list Z)) (x: Z) (i: Z) (b: Z) (n: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_result_116 x b ) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (x = (Znth (i) (input_l) (0))) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_score_prefix_116 i input_l score_prefix ) ” 
  &&  “ ((sublist (0) (i) (cur_scores)) = score_prefix) ” 
  &&  “ (bit_count_result_116 x b ) ” 
  &&  “ (n = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ”
  &&  (((bin + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin i 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_scores 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_scores 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_scores 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_scores 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_output 0))
  **  (IntArray.missing_i data j 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_output 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_output 0))
  **  (IntArray.missing_i data j 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_output 0))
  **  (IntArray.missing_i data j 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_output 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_19 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_output 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_20 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_21 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_22 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_23 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_scores 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_24 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_scores 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_25 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_scores 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_26 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin j 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_27 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_scores 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_28 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin j 0 arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_29 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_scores 0) < (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_30 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((Znth j cur_output 0) < (Znth (j - 1 ) cur_output 0)) ” 
  &&  “ ((Znth j cur_scores 0) = (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ ((Znth j cur_scores 0) >= (Znth (j - 1 ) cur_scores 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_inner_state_116 i j input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) cur_scores 0)) (cur_scores)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j cur_output 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_output 0)) (cur_output)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_31_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 i input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (bin <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (cur_scores))) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition p116_sort_array_partial_solve_wit_31_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (cur_scores: (@list Z)) (cur_output: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 i input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ (bin <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (cur_scores))) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (cur_output)) = arr_size_pre) ” 
  &&  “ ((Zlength (cur_scores)) = arr_size_pre) ” 
  &&  “ (sort_outer_state_116 i input_l cur_output cur_scores ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full bin arr_size_pre cur_scores )
  **  (IntArray.full data arr_size_pre cur_output )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
.

Definition p116_sort_array_partial_solve_wit_31 := p116_sort_array_partial_solve_wit_31_pure -> p116_sort_array_partial_solve_wit_31_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_p116_sort_array_safety_wit_1 : p116_sort_array_safety_wit_1.
Axiom proof_of_p116_sort_array_safety_wit_2 : p116_sort_array_safety_wit_2.
Axiom proof_of_p116_sort_array_safety_wit_3 : p116_sort_array_safety_wit_3.
Axiom proof_of_p116_sort_array_safety_wit_4 : p116_sort_array_safety_wit_4.
Axiom proof_of_p116_sort_array_safety_wit_5 : p116_sort_array_safety_wit_5.
Axiom proof_of_p116_sort_array_safety_wit_6 : p116_sort_array_safety_wit_6.
Axiom proof_of_p116_sort_array_safety_wit_7 : p116_sort_array_safety_wit_7.
Axiom proof_of_p116_sort_array_safety_wit_8 : p116_sort_array_safety_wit_8.
Axiom proof_of_p116_sort_array_safety_wit_9 : p116_sort_array_safety_wit_9.
Axiom proof_of_p116_sort_array_safety_wit_10 : p116_sort_array_safety_wit_10.
Axiom proof_of_p116_sort_array_safety_wit_11 : p116_sort_array_safety_wit_11.
Axiom proof_of_p116_sort_array_safety_wit_12 : p116_sort_array_safety_wit_12.
Axiom proof_of_p116_sort_array_safety_wit_13 : p116_sort_array_safety_wit_13.
Axiom proof_of_p116_sort_array_safety_wit_14 : p116_sort_array_safety_wit_14.
Axiom proof_of_p116_sort_array_safety_wit_15 : p116_sort_array_safety_wit_15.
Axiom proof_of_p116_sort_array_safety_wit_16 : p116_sort_array_safety_wit_16.
Axiom proof_of_p116_sort_array_safety_wit_17 : p116_sort_array_safety_wit_17.
Axiom proof_of_p116_sort_array_safety_wit_18 : p116_sort_array_safety_wit_18.
Axiom proof_of_p116_sort_array_safety_wit_19 : p116_sort_array_safety_wit_19.
Axiom proof_of_p116_sort_array_safety_wit_20 : p116_sort_array_safety_wit_20.
Axiom proof_of_p116_sort_array_safety_wit_21 : p116_sort_array_safety_wit_21.
Axiom proof_of_p116_sort_array_safety_wit_22 : p116_sort_array_safety_wit_22.
Axiom proof_of_p116_sort_array_safety_wit_23 : p116_sort_array_safety_wit_23.
Axiom proof_of_p116_sort_array_safety_wit_24 : p116_sort_array_safety_wit_24.
Axiom proof_of_p116_sort_array_safety_wit_25 : p116_sort_array_safety_wit_25.
Axiom proof_of_p116_sort_array_safety_wit_26 : p116_sort_array_safety_wit_26.
Axiom proof_of_p116_sort_array_safety_wit_27 : p116_sort_array_safety_wit_27.
Axiom proof_of_p116_sort_array_safety_wit_28 : p116_sort_array_safety_wit_28.
Axiom proof_of_p116_sort_array_safety_wit_29 : p116_sort_array_safety_wit_29.
Axiom proof_of_p116_sort_array_safety_wit_30 : p116_sort_array_safety_wit_30.
Axiom proof_of_p116_sort_array_safety_wit_31 : p116_sort_array_safety_wit_31.
Axiom proof_of_p116_sort_array_safety_wit_32 : p116_sort_array_safety_wit_32.
Axiom proof_of_p116_sort_array_safety_wit_33 : p116_sort_array_safety_wit_33.
Axiom proof_of_p116_sort_array_safety_wit_34 : p116_sort_array_safety_wit_34.
Axiom proof_of_p116_sort_array_safety_wit_35 : p116_sort_array_safety_wit_35.
Axiom proof_of_p116_sort_array_safety_wit_36 : p116_sort_array_safety_wit_36.
Axiom proof_of_p116_sort_array_safety_wit_37 : p116_sort_array_safety_wit_37.
Axiom proof_of_p116_sort_array_safety_wit_38 : p116_sort_array_safety_wit_38.
Axiom proof_of_p116_sort_array_safety_wit_39 : p116_sort_array_safety_wit_39.
Axiom proof_of_p116_sort_array_safety_wit_40 : p116_sort_array_safety_wit_40.
Axiom proof_of_p116_sort_array_safety_wit_41 : p116_sort_array_safety_wit_41.
Axiom proof_of_p116_sort_array_safety_wit_42 : p116_sort_array_safety_wit_42.
Axiom proof_of_p116_sort_array_safety_wit_43 : p116_sort_array_safety_wit_43.
Axiom proof_of_p116_sort_array_safety_wit_44 : p116_sort_array_safety_wit_44.
Axiom proof_of_p116_sort_array_safety_wit_45 : p116_sort_array_safety_wit_45.
Axiom proof_of_p116_sort_array_safety_wit_46 : p116_sort_array_safety_wit_46.
Axiom proof_of_p116_sort_array_safety_wit_47 : p116_sort_array_safety_wit_47.
Axiom proof_of_p116_sort_array_safety_wit_48 : p116_sort_array_safety_wit_48.
Axiom proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Axiom proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Axiom proof_of_p116_sort_array_entail_wit_3 : p116_sort_array_entail_wit_3.
Axiom proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Axiom proof_of_p116_sort_array_entail_wit_5 : p116_sort_array_entail_wit_5.
Axiom proof_of_p116_sort_array_entail_wit_6 : p116_sort_array_entail_wit_6.
Axiom proof_of_p116_sort_array_entail_wit_7 : p116_sort_array_entail_wit_7.
Axiom proof_of_p116_sort_array_entail_wit_8 : p116_sort_array_entail_wit_8.
Axiom proof_of_p116_sort_array_entail_wit_9 : p116_sort_array_entail_wit_9.
Axiom proof_of_p116_sort_array_entail_wit_10 : p116_sort_array_entail_wit_10.
Axiom proof_of_p116_sort_array_entail_wit_11 : p116_sort_array_entail_wit_11.
Axiom proof_of_p116_sort_array_entail_wit_12_1 : p116_sort_array_entail_wit_12_1.
Axiom proof_of_p116_sort_array_entail_wit_12_2 : p116_sort_array_entail_wit_12_2.
Axiom proof_of_p116_sort_array_entail_wit_12_3 : p116_sort_array_entail_wit_12_3.
Axiom proof_of_p116_sort_array_entail_wit_12_4 : p116_sort_array_entail_wit_12_4.
Axiom proof_of_p116_sort_array_entail_wit_13 : p116_sort_array_entail_wit_13.
Axiom proof_of_p116_sort_array_return_wit_1 : p116_sort_array_return_wit_1.
Axiom proof_of_p116_sort_array_partial_solve_wit_1 : p116_sort_array_partial_solve_wit_1.
Axiom proof_of_p116_sort_array_partial_solve_wit_2_pure : p116_sort_array_partial_solve_wit_2_pure.
Axiom proof_of_p116_sort_array_partial_solve_wit_2 : p116_sort_array_partial_solve_wit_2.
Axiom proof_of_p116_sort_array_partial_solve_wit_3 : p116_sort_array_partial_solve_wit_3.
Axiom proof_of_p116_sort_array_partial_solve_wit_4 : p116_sort_array_partial_solve_wit_4.
Axiom proof_of_p116_sort_array_partial_solve_wit_5_pure : p116_sort_array_partial_solve_wit_5_pure.
Axiom proof_of_p116_sort_array_partial_solve_wit_5 : p116_sort_array_partial_solve_wit_5.
Axiom proof_of_p116_sort_array_partial_solve_wit_6 : p116_sort_array_partial_solve_wit_6.
Axiom proof_of_p116_sort_array_partial_solve_wit_7_pure : p116_sort_array_partial_solve_wit_7_pure.
Axiom proof_of_p116_sort_array_partial_solve_wit_7 : p116_sort_array_partial_solve_wit_7.
Axiom proof_of_p116_sort_array_partial_solve_wit_8 : p116_sort_array_partial_solve_wit_8.
Axiom proof_of_p116_sort_array_partial_solve_wit_9 : p116_sort_array_partial_solve_wit_9.
Axiom proof_of_p116_sort_array_partial_solve_wit_10 : p116_sort_array_partial_solve_wit_10.
Axiom proof_of_p116_sort_array_partial_solve_wit_11 : p116_sort_array_partial_solve_wit_11.
Axiom proof_of_p116_sort_array_partial_solve_wit_12 : p116_sort_array_partial_solve_wit_12.
Axiom proof_of_p116_sort_array_partial_solve_wit_13 : p116_sort_array_partial_solve_wit_13.
Axiom proof_of_p116_sort_array_partial_solve_wit_14 : p116_sort_array_partial_solve_wit_14.
Axiom proof_of_p116_sort_array_partial_solve_wit_15 : p116_sort_array_partial_solve_wit_15.
Axiom proof_of_p116_sort_array_partial_solve_wit_16 : p116_sort_array_partial_solve_wit_16.
Axiom proof_of_p116_sort_array_partial_solve_wit_17 : p116_sort_array_partial_solve_wit_17.
Axiom proof_of_p116_sort_array_partial_solve_wit_18 : p116_sort_array_partial_solve_wit_18.
Axiom proof_of_p116_sort_array_partial_solve_wit_19 : p116_sort_array_partial_solve_wit_19.
Axiom proof_of_p116_sort_array_partial_solve_wit_20 : p116_sort_array_partial_solve_wit_20.
Axiom proof_of_p116_sort_array_partial_solve_wit_21 : p116_sort_array_partial_solve_wit_21.
Axiom proof_of_p116_sort_array_partial_solve_wit_22 : p116_sort_array_partial_solve_wit_22.
Axiom proof_of_p116_sort_array_partial_solve_wit_23 : p116_sort_array_partial_solve_wit_23.
Axiom proof_of_p116_sort_array_partial_solve_wit_24 : p116_sort_array_partial_solve_wit_24.
Axiom proof_of_p116_sort_array_partial_solve_wit_25 : p116_sort_array_partial_solve_wit_25.
Axiom proof_of_p116_sort_array_partial_solve_wit_26 : p116_sort_array_partial_solve_wit_26.
Axiom proof_of_p116_sort_array_partial_solve_wit_27 : p116_sort_array_partial_solve_wit_27.
Axiom proof_of_p116_sort_array_partial_solve_wit_28 : p116_sort_array_partial_solve_wit_28.
Axiom proof_of_p116_sort_array_partial_solve_wit_29 : p116_sort_array_partial_solve_wit_29.
Axiom proof_of_p116_sort_array_partial_solve_wit_30 : p116_sort_array_partial_solve_wit_30.
Axiom proof_of_p116_sort_array_partial_solve_wit_31_pure : p116_sort_array_partial_solve_wit_31_pure.
Axiom proof_of_p116_sort_array_partial_solve_wit_31 : p116_sort_array_partial_solve_wit_31.

End VC_Correct.
