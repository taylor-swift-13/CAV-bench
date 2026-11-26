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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data (i + 1 ) (app (copied_prefix) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
|--
  “ False ”
.

Definition p116_sort_array_safety_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ ((b + (n % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b + (n % ( 2 ) ) )) ”
.

Definition p116_sort_array_safety_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p116_sort_array_safety_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p116_sort_array_safety_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> (b + (n % ( 2 ) ) ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p116_sort_array_safety_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "b" ) )) # Int  |-> (b + (n % ( 2 ) ) ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p116_sort_array_safety_wit_19 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n <= 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (IntArray.full bin (i + 1 ) (app (bit_prefix) ((cons (b) (nil)))) )
  **  (IntArray.undef_seg bin (i + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p116_sort_array_safety_wit_20 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p116_sort_array_safety_wit_21 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_outer_state_116 i input_l data_l score_l ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_22 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_23 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_24 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_25 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_26 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_27 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_28 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_29 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_30 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_31 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_32 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_33 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_34 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_35 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j data_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_36 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_37 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_38 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_39 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_40 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_41 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p116_sort_array_safety_wit_42 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_43 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p116_sort_array_safety_wit_44 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) <> (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_45 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) >= (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_46 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_47 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p116_sort_array_safety_wit_48 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ (j >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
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
  EX (copied_prefix: (@list Z))  (copied_suffix: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full retval_2 0 copied_prefix )
  **  (IntArray.undef_seg retval_2 0 arr_size_pre )
.

Definition p116_sort_array_entail_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix_2: (@list Z)) (copied_suffix_2: (@list Z)) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix_2) (copied_suffix_2))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full data (i + 1 ) (app (copied_prefix_2) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
|--
  EX (copied_prefix: (@list Z))  (copied_suffix: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((i + 1 ) = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data (i + 1 ) copied_prefix )
  **  (IntArray.undef_seg data (i + 1 ) arr_size_pre )
.

Definition p116_sort_array_entail_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.undef_full retval arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
|--
  EX (bit_prefix: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 0 input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full retval 0 bit_prefix )
  **  (IntArray.undef_seg retval 0 arr_size_pre )
.

Definition p116_sort_array_entail_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix_2: (@list Z)) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix_2 ) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix_2 )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  EX (bit_prefix: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l retval 0 ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
.

Definition p116_sort_array_entail_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix_2: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix_2 )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  EX (bit_prefix: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= (n ÷ 2 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l (n ÷ 2 ) (b + (n % ( 2 ) ) ) ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
.

Definition p116_sort_array_entail_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix_2: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n <= 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix_2 ) ”
  &&  (IntArray.full bin (i + 1 ) (app (bit_prefix_2) ((cons (b) (nil)))) )
  **  (IntArray.undef_seg bin (i + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
|--
  EX (bit_prefix: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((i + 1 ) = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 (i + 1 ) input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin (i + 1 ) bit_prefix )
  **  (IntArray.undef_seg bin (i + 1 ) arr_size_pre )
.

Definition p116_sort_array_entail_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_outer_state_116 0 input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_outer_state_116 i input_l data_l_2 score_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l_2 )
  **  (IntArray.full bin arr_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i 1 input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_9_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ ((Znth j score_l_2 0) < (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 score_l_2 ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l_2 0)) (data_l_2)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= (Znth j score_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_9_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ ((Znth j data_l_2 0) < (Znth (j - 1 ) data_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) = (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) >= (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 score_l_2 ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2)))) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l_2 0)) (data_l_2)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= (Znth j score_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_9_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ ((Znth j data_l_2 0) >= (Znth (j - 1 ) data_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) = (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) >= (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 score_l_2 ) ”
  &&  (IntArray.full data arr_size_pre data_l_2 )
  **  (IntArray.full bin arr_size_pre score_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_9_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ ((Znth j score_l_2 0) <> (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ ((Znth j score_l_2 0) >= (Znth (j - 1 ) score_l_2 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 score_l_2 ) ”
  &&  (IntArray.full bin arr_size_pre score_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l_2 )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i (j + 1 ) input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ (j >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l_2 score_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l_2 )
  **  (IntArray.full bin arr_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_outer_state_116 (i + 1 ) input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_entail_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (score_l_2: (@list Z)) (data_l_2: (@list Z)) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_outer_state_116 i input_l data_l_2 score_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l_2 )
  **  (IntArray.full bin arr_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (data_l: (@list Z)) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (problem_116_spec input_l data_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
.

Definition p116_sort_array_return_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (data_l: (@list Z)) (score_l: (@list Z)) (i: Z) (out: Z) (data_2: Z) (bin: Z) (m: Z) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (problem_116_spec input_l data_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data_2 arr_size_pre data_l )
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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
  **  (IntArray.undef_seg data i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full data i copied_prefix )
  **  (IntArray.undef_seg data i arr_size_pre )
.

Definition p116_sort_array_partial_solve_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full data i copied_prefix )
  **  (IntArray.undef_seg data i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full data i copied_prefix )
.

Definition p116_sort_array_partial_solve_wit_5_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
  **  (IntArray.undef_seg data i arr_size_pre )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition p116_sort_array_partial_solve_wit_5_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (i: Z) (copied_prefix: (@list Z)) (copied_suffix: (@list Z)) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
  **  (IntArray.undef_seg data i arr_size_pre )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (i >= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (input_l = (app (copied_prefix) (copied_suffix))) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (copied_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin = 0) ” 
  &&  “ (m = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data i copied_prefix )
.

Definition p116_sort_array_partial_solve_wit_5 := p116_sort_array_partial_solve_wit_5_pure -> p116_sort_array_partial_solve_wit_5_aux.

Definition p116_sort_array_partial_solve_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i data i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
.

Definition p116_sort_array_partial_solve_wit_7_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  ((( &( "n" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p116_sort_array_partial_solve_wit_7_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (bit_prefix: (@list Z)) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (i = (Zlength (bit_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (IntArray.full data arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
.

Definition p116_sort_array_partial_solve_wit_7 := p116_sort_array_partial_solve_wit_7_pure -> p116_sort_array_partial_solve_wit_7_aux.

Definition p116_sort_array_partial_solve_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (bit_prefix: (@list Z)) (b: Z) (m: Z) (bin: Z) (data: Z) (out: Z) (n: Z) (i: Z) ,
  “ (n <= 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
  **  (IntArray.undef_seg bin i arr_size_pre )
|--
  “ (n <= 0) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (m = 0) ” 
  &&  “ (bit_count_state_at_116 i input_l n b ) ” 
  &&  “ (sort_score_prefix_116 i input_l bit_prefix ) ”
  &&  (((bin + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg bin (i + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre input_l )
  **  (IntArray.full bin i bit_prefix )
.

Definition p116_sort_array_partial_solve_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
|--
  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j score_l 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
.

Definition p116_sort_array_partial_solve_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) score_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
.

Definition p116_sort_array_partial_solve_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j score_l 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
.

Definition p116_sort_array_partial_solve_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) score_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
.

Definition p116_sort_array_partial_solve_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j data_l 0))
  **  (IntArray.missing_i data j 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) data_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j data_l 0))
  **  (IntArray.missing_i data j 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j data_l 0))
  **  (IntArray.missing_i data j 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) data_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_19 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) data_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_20 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_21 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_22 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_23 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j score_l 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_24 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |-> (Znth j score_l 0))
  **  (IntArray.missing_i bin j 0 arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_25 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) score_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_26 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin j 0 arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_27 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) score_l 0))
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_28 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin j 0 arr_size_pre score_l )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_29 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j score_l 0) < (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_30 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (m: Z) (bin: Z) (data: Z) (out: Z) (j: Z) (i: Z) (score_l: (@list Z)) (data_l: (@list Z)) ,
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (IntArray.full bin arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth j data_l 0) < (Znth (j - 1 ) data_l 0)) ” 
  &&  “ ((Znth j score_l 0) = (Znth (j - 1 ) score_l 0)) ” 
  &&  “ ((Znth j score_l 0) >= (Znth (j - 1 ) score_l 0)) ” 
  &&  “ (j < arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (sort_inner_state_116 i j input_l data_l score_l ) ”
  &&  (((bin + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i bin (j - 1 ) 0 arr_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  (IntArray.full data arr_size_pre (replace_Znth ((j - 1 )) ((Znth j data_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) data_l 0)) (data_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p116_sort_array_partial_solve_wit_31_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (data_l: (@list Z)) (score_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (problem_116_spec input_l data_l ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "bin" ) )) # Ptr  |-> bin)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
|--
  “ (bin <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (0 <= arr_size_pre) ”
.

Definition p116_sort_array_partial_solve_wit_31_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (data_l: (@list Z)) (score_l: (@list Z)) (i: Z) (out: Z) (data: Z) (bin: Z) (m: Z) ,
  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (problem_116_spec input_l data_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
  **  (IntArray.full bin arr_size_pre score_l )
|--
  “ (bin <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (problem_116_pre input_l ) ” 
  &&  “ (sort_array_116_int_range input_l ) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (data_l))) ” 
  &&  “ (arr_size_pre = (Zlength (score_l))) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (bin <> 0) ” 
  &&  “ (INT_MIN <= m) ” 
  &&  “ (m <= INT_MAX) ” 
  &&  “ (problem_116_spec input_l data_l ) ”
  &&  (IntArray.full bin arr_size_pre score_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> arr_size_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data arr_size_pre data_l )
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
Axiom proof_of_p116_sort_array_entail_wit_9_1 : p116_sort_array_entail_wit_9_1.
Axiom proof_of_p116_sort_array_entail_wit_9_2 : p116_sort_array_entail_wit_9_2.
Axiom proof_of_p116_sort_array_entail_wit_9_3 : p116_sort_array_entail_wit_9_3.
Axiom proof_of_p116_sort_array_entail_wit_9_4 : p116_sort_array_entail_wit_9_4.
Axiom proof_of_p116_sort_array_entail_wit_10 : p116_sort_array_entail_wit_10.
Axiom proof_of_p116_sort_array_entail_wit_11 : p116_sort_array_entail_wit_11.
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
