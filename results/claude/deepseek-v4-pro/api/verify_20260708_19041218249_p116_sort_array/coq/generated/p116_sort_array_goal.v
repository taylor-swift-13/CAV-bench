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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 arr_size_pre )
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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 arr_size_pre )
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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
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
  **  (IntArray.undef_full retval_2 arr_size_pre )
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
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) (input_l))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_7 := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_8 := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ False ”
.

Definition p116_sort_array_safety_wit_9 := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_10 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_11 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_12 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i data_l 0)))) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  (IntArray.full data arr_size data_l )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_13 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_14 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((b + (n % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b + (n % ( 2 ) ) )) ”
.

Definition p116_sort_array_safety_wit_15 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p116_sort_array_safety_wit_16 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p116_sort_array_safety_wit_17 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> (b + (n % ( 2 ) ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p116_sort_array_safety_wit_18 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> (b + (n % ( 2 ) ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p116_sort_array_safety_wit_19 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  (IntArray.full bin arr_size (replace_Znth (i) (b) (bin_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_20 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_21 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (sort_outer_state_116 i input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_22 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_23 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_24 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_25 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_26 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_27 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_28 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_29 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_30 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_31 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_32 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_33 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_34 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_35 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_36 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_37 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_38 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_39 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_40 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_41 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_42 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_43 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_44 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ (j >= arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_45 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) <> (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_46 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) >= (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_47 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth ((j - 1 )) ((Znth j bin_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)))) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_48 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth ((j - 1 )) ((Znth j bin_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)))) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> (Znth j bin_l 0))
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_entail_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ”
  &&  (IntArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.seg retval_2 0 0 (sublist (0) (0) (input_l)) )
  **  (IntArray.undef_seg retval_2 0 arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_entail_wit_2 := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) (input_l))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 (i + 1 ) (sublist (0) ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg data (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_3 := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 0 data_l (sublist (0) (0) (bin_l)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full retval arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_4 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i data_l 0)))) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l_2)) ) ”
  &&  (IntArray.full data arr_size data_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l_2 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
|--
  EX (x: Z)  (bin_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x retval 0 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l )
.

Definition p116_sort_array_entail_wit_5 := 
forall (x_2: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l_2: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n > 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x_2 n b ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l_2 )
|--
  EX (x: Z)  (bin_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x (n ÷ 2 ) (b + (n % ( 2 ) ) ) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l )
.

Definition p116_sort_array_entail_wit_6 := 
forall (input_l: (@list Z)) (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l_2: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  (IntArray.full bin arr_size (replace_Znth (i) (b) (bin_l_2)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
|--
  EX (arr: Z)  (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 (i + 1 ) data_l (sublist (0) ((i + 1 )) (bin_l)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_7 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l_2 (sublist (0) (i) (bin_l_2)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l_2 )
  **  (IntArray.full bin arr_size bin_l_2 )
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (sort_outer_state_116 0 input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_8 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (sort_outer_state_116 i input_l data_l_2 bin_l_2 ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l_2 )
  **  (IntArray.full bin arr_size bin_l_2 )
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (1 <= 1) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (sort_inner_state_116 i 1 input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_9 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ (j >= arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 bin_l_2 ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l_2 )
  **  (IntArray.full bin arr_size bin_l_2 )
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size) ” 
  &&  “ (sort_outer_state_116 (i + 1 ) input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_10_1 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l_2 0) < (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 bin_l_2 ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth ((j - 1 )) ((Znth j bin_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) bin_l_2 0)) (bin_l_2)))) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l_2 0)) (data_l_2)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= (Znth j bin_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_10_2 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l_2 0) < (Znth (j - 1 ) data_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) = (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) >= (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 bin_l_2 ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth ((j - 1 )) ((Znth j bin_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) bin_l_2 0)) (bin_l_2)))) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l_2 0)) (data_l_2)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= (Znth j bin_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_10_3 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l_2 0) >= (Znth (j - 1 ) data_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) = (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) >= (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 bin_l_2 ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l_2 )
  **  (IntArray.full bin arr_size bin_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_entail_wit_10_4 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l_2: (@list Z)) (data_l_2: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l_2 0) <> (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ ((Znth j bin_l_2 0) >= (Znth (j - 1 ) bin_l_2 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 bin_l_2 ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l_2 )
  **  (IntArray.full arr arr_size input_l )
|--
  EX (bin_l: (@list Z))  (data_l: (@list Z)) ,
  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_return_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (arr: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data_2: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (sort_outer_state_116 i input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data_2 arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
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
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.undef_seg data i arr_size )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (((arr + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr i 0 arr_size input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.undef_seg data i arr_size )
.

Definition p116_sort_array_partial_solve_wit_4 := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full arr arr_size input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.undef_seg data i arr_size )
|--
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
.

Definition p116_sort_array_partial_solve_wit_5_pure := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.undef_seg data i arr_size )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (arr_size >= 0) ” 
  &&  “ (arr_size < INT_MAX) ”
.

Definition p116_sort_array_partial_solve_wit_5_aux := 
forall (input_l: (@list Z)) (m: Z) (bin: Z) (arr: Z) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.undef_seg data i arr_size )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (arr_size >= 0) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.seg data 0 i (sublist (0) (i) (input_l)) )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_5 := p116_sort_array_partial_solve_wit_5_pure -> p116_sort_array_partial_solve_wit_5_aux.

Definition p116_sort_array_partial_solve_wit_6 := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |-> (Znth i data_l 0))
  **  (IntArray.missing_i data i 0 arr_size data_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_7_pure := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  (IntArray.full data arr_size data_l )
  **  ((( &( "n" ) )) # Int  |-> (Znth i data_l 0))
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((Znth i data_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i data_l 0)) ”
.

Definition p116_sort_array_partial_solve_wit_7_aux := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  (IntArray.full data arr_size data_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth i data_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i data_l 0)) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i data_l (sublist (0) (i) (bin_l)) ) ”
  &&  (IntArray.full data arr_size data_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_7 := p116_sort_array_partial_solve_wit_7_pure -> p116_sort_array_partial_solve_wit_7_aux.

Definition p116_sort_array_partial_solve_wit_8 := 
forall (x: Z) (n: Z) (b: Z) (m: Z) (i: Z) (bin: Z) (bin_l: (@list Z)) (arr_size: Z) (data: Z) (out: Z) ,
  “ (n <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full bin arr_size bin_l )
|--
  “ (n <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_116 x n b ) ”
  &&  (((bin + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin i 0 arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
.

Definition p116_sort_array_partial_solve_wit_9 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j bin_l 0))
  **  (IntArray.missing_i bin j 0 arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_10 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) bin_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_11 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j bin_l 0))
  **  (IntArray.missing_i bin j 0 arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_12 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) bin_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_13 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j data_l 0))
  **  (IntArray.missing_i data j 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_14 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) data_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_15 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j data_l 0))
  **  (IntArray.missing_i data j 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_16 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j data_l 0))
  **  (IntArray.missing_i data j 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_17 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) data_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_18 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_19 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) data_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_20 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_21 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_22 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_23 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j bin_l 0))
  **  (IntArray.missing_i bin j 0 arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_24 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j bin_l 0))
  **  (IntArray.missing_i bin j 0 arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_25 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) bin_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_26 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin j 0 arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_27 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) bin_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_28 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin j 0 arr_size bin_l )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_29 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j bin_l 0) < (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_30 := 
forall (input_l: (@list Z)) (m: Z) (i: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (j: Z) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j bin_l 0) = (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ ((Znth j bin_l 0) >= (Znth (j - 1 ) bin_l 0)) ” 
  &&  “ (j < arr_size) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size (replace_Znth (j) ((Znth (j - 1 ) bin_l 0)) (bin_l)) )
  **  (IntArray.full data arr_size (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full arr arr_size input_l )
.

Definition p116_sort_array_partial_solve_wit_31_pure := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (sort_outer_state_116 i input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  (IntArray.full bin arr_size bin_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= arr_size) ” 
  &&  “ (arr_size = (Zlength (bin_l))) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (bin <> 0) ”
.

Definition p116_sort_array_partial_solve_wit_31_aux := 
forall (input_l: (@list Z)) (m: Z) (arr: Z) (bin: Z) (bin_l: (@list Z)) (data_l: (@list Z)) (data: Z) (out: Z) (arr_size: Z) (i: Z) ,
  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (sort_outer_state_116 i input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full bin arr_size bin_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (0 <= arr_size) ” 
  &&  “ (arr_size = (Zlength (bin_l))) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (sort_outer_state_116 i input_l data_l bin_l ) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ”
  &&  (IntArray.full bin arr_size bin_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size)
  **  (IntArray.full data arr_size data_l )
  **  (IntArray.full arr arr_size input_l )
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
Axiom proof_of_p116_sort_array_entail_wit_10_1 : p116_sort_array_entail_wit_10_1.
Axiom proof_of_p116_sort_array_entail_wit_10_2 : p116_sort_array_entail_wit_10_2.
Axiom proof_of_p116_sort_array_entail_wit_10_3 : p116_sort_array_entail_wit_10_3.
Axiom proof_of_p116_sort_array_entail_wit_10_4 : p116_sort_array_entail_wit_10_4.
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
