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
Require Import p088_sort_array.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p088_sort_array -----*)

Definition p088_sort_array_safety_wit_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_2 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_3 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (array_size_pre <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_4 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t: Z) (l1: (@list Z)) (array_size: Z) (i: Z) ,
  “ (i < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (l1) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) array_size )
  **  (IntArray.full array_pre array_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p088_sort_array_safety_wit_5 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  “ ((((Znth 0 input_l 0) + (Znth (array_size - 1 ) input_l 0) ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p088_sort_array_safety_wit_6 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  “ (((Znth 0 input_l 0) + (Znth (array_size - 1 ) input_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 0 input_l 0) + (Znth (array_size - 1 ) input_l 0) )) ”
.

Definition p088_sort_array_safety_wit_7 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  “ ((array_size - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (array_size - 1 )) ”
.

Definition p088_sort_array_safety_wit_8 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
  **  (IntArray.full array array_size input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_9 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p088_sort_array_safety_wit_10 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p088_sort_array_safety_wit_11 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_12 := 
forall (input_l: (@list Z)) (sorted_l: (@list Z)) (array_size: Z) (data: Z) (array: Z) (i: Z) ,
  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (((0 < array_size) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size) ((array_size ÷ 2 )) (sorted_l)) )) ” 
  &&  “ (0 <= i) ”
  &&  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full data array_size sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array)
  **  (IntArray.full array array_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_13 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t_val: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t_val)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ ((array_size <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p088_sort_array_safety_wit_14 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t_val: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t_val)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p088_sort_array_safety_wit_15 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (((array_size - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((array_size - 1 ) - i )) ”
.

Definition p088_sort_array_safety_wit_16 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ ((array_size - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (array_size - 1 )) ”
.

Definition p088_sort_array_safety_wit_17 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p088_sort_array_safety_wit_18 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0)) ((reverse_loop (array_size) (i) (sorted_l)))) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (((array_size - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((array_size - 1 ) - i )) ”
.

Definition p088_sort_array_safety_wit_19 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0)) ((reverse_loop (array_size) (i) (sorted_l)))) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ ((array_size - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (array_size - 1 )) ”
.

Definition p088_sort_array_safety_wit_20 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0)) ((reverse_loop (array_size) (i) (sorted_l)))) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p088_sort_array_safety_wit_21 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (replace_Znth (((array_size - 1 ) - i )) ((Znth i (reverse_loop (array_size) (i) (sorted_l)) 0)) ((replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0)) ((reverse_loop (array_size) (i) (sorted_l)))))) )
  **  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p088_sort_array_entail_wit_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (array_size_pre = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  EX (output_l: (@list Z))  (i: Z) ,
  “ (i = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (array_size_pre = 0) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (output_l = nil) ” 
  &&  “ (problem_88_spec input_l output_l ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full retval_2 array_size_pre output_l )
.

Definition p088_sort_array_entail_wit_2 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (array_size_pre <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  EX (l1: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (0) (input_l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.seg retval_2 0 0 l1 )
  **  (IntArray.undef_seg retval_2 0 array_size_pre )
  **  (IntArray.full array_pre array_size_pre input_l )
.

Definition p088_sort_array_entail_wit_3 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t: Z) (l1_2: (@list Z)) (array_size: Z) (i: Z) ,
  “ (i < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1_2 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (l1_2) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) array_size )
  **  (IntArray.full array_pre array_size input_l )
|--
  EX (l1: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix ((i + 1 )) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) l1 )
  **  (IntArray.undef_seg data (i + 1 ) array_size )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_entail_wit_4 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t: Z) (l1: (@list Z)) (array_size: Z) (i: Z) ,
  “ (i >= array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg data 0 i l1 )
  **  (IntArray.undef_seg data i array_size )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (array_size = (Zlength (input_l))) ”
  &&  (IntArray.full data array_size input_l )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_entail_wit_5 := 
forall (input_l: (@list Z)) (array_size: Z) (data: Z) (array: Z) (sorted_l: (@list Z)) ,
  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (((array_size = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l )) ” 
  &&  “ (((0 < array_size) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size) ((array_size ÷ 2 )) (sorted_l)) )) ” 
  &&  “ (array_size = (Zlength (input_l))) ”
  &&  (IntArray.full data array_size sorted_l )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array array_size input_l )
|--
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
.

Definition p088_sort_array_entail_wit_6 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ ((((Znth 0 input_l 0) + (Znth (array_size - 1 ) input_l 0) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
|--
  EX (i: Z)  (data: Z)  (sorted_l: (@list Z)) ,
  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (((0 < array_size) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size) ((array_size ÷ 2 )) (sorted_l)) )) ” 
  &&  “ (0 <= i) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full data array_size sorted_l )
  **  (IntArray.full array array_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
.

Definition p088_sort_array_entail_wit_7 := 
forall (array_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (array_size: Z) (data: Z) (array: Z) (i: Z) ,
  “ (array_size = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (((0 < array_size) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size) ((array_size ÷ 2 )) (sorted_l_2)) )) ” 
  &&  “ (0 <= i) ”
  &&  (IntArray.full data array_size sorted_l_2 )
  **  ((( &( "array" ) )) # Ptr  |-> array)
  **  (IntArray.full array array_size input_l )
|--
  EX (out: Z)  (t_val: Z)  (sorted_l: (@list Z)) ,
  “ (0 < array_size) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - 0 )) ” 
  &&  “ (((array_size - 1 ) - 0 ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((( &( "t" ) )) # Int  |-> t_val)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data array_size (reverse_loop (array_size) (0) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_entail_wit_8 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l_2: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (replace_Znth (((array_size - 1 ) - i )) ((Znth i (reverse_loop (array_size) (i) (sorted_l_2)) 0)) ((replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l_2)) 0)) ((reverse_loop (array_size) (i) (sorted_l_2)))))) )
  **  (IntArray.full array_pre array_size input_l )
|--
  EX (sorted_l: (@list Z)) ,
  “ (0 < array_size) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (array_size ÷ 2 )) ” 
  &&  “ ((i + 1 ) < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - (i + 1 ) )) ” 
  &&  “ (((array_size - 1 ) - (i + 1 ) ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) ((i + 1 )) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_entail_wit_9_1 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i >= (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
|--
  EX (output_l: (@list Z)) ,
  “ (array_size = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size)
  **  (IntArray.full data array_size output_l )
.

Definition p088_sort_array_entail_wit_9_2 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ ((((Znth 0 input_l 0) + (Znth (array_size - 1 ) input_l 0) ) % ( 2 ) ) <> 0) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
  **  ((( &( "array" ) )) # Ptr  |-> array)
|--
  EX (data: Z)  (out: Z)  (output_l: (@list Z))  (t_val: Z)  (i_val: Z) ,
  “ (array_size = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i_val)
  **  ((( &( "t" ) )) # Int  |-> t_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size)
  **  (IntArray.full data array_size output_l )
.

Definition p088_sort_array_return_wit_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (array_size: Z) (out: Z) (data_2: Z) ,
  “ (array_size = (Zlength (output_l_2))) ” 
  &&  “ (problem_88_spec input_l output_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size)
  **  (IntArray.full data_2 array_size output_l_2 )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre output_l )
.

Definition p088_sort_array_return_wit_2 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (t: Z) (array_size: Z) (out: Z) (data_2: Z) ,
  “ (i = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (array_size = 0) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (output_l_2 = nil) ” 
  &&  “ (problem_88_spec input_l output_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size)
  **  (IntArray.full data_2 array_size output_l_2 )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre output_l )
.

Definition p088_sort_array_partial_solve_wit_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
.

Definition p088_sort_array_partial_solve_wit_2_pure := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (array_size_pre >= 0) ” 
  &&  “ (array_size_pre < INT_MAX) ”
.

Definition p088_sort_array_partial_solve_wit_2_aux := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (array_size_pre >= 0) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
.

Definition p088_sort_array_partial_solve_wit_2 := p088_sort_array_partial_solve_wit_2_pure -> p088_sort_array_partial_solve_wit_2_aux.

Definition p088_sort_array_partial_solve_wit_3 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t: Z) (l1: (@list Z)) (array_size: Z) (i: Z) ,
  “ (i < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.seg data 0 i l1 )
  **  (IntArray.undef_seg data i array_size )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (i < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((array_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i array_pre i 0 array_size input_l )
  **  (IntArray.seg data 0 i l1 )
  **  (IntArray.undef_seg data i array_size )
.

Definition p088_sort_array_partial_solve_wit_4 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (t: Z) (l1: (@list Z)) (array_size: Z) (i: Z) ,
  “ (i < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full array_pre array_size input_l )
  **  (IntArray.seg data 0 i l1 )
  **  (IntArray.undef_seg data i array_size )
|--
  “ (i < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (l1 = (copy_prefix (i) (input_l))) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) array_size )
  **  (IntArray.full array_pre array_size input_l )
  **  (IntArray.seg data 0 i l1 )
.

Definition p088_sort_array_partial_solve_wit_5_pure := 
forall (input_l: (@list Z)) (array_size: Z) (data: Z) (array: Z) ,
  “ (array_size = (Zlength (input_l))) ”
  &&  ((( &( "array_size" ) )) # Int  |-> array_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full data array_size input_l )
  **  ((( &( "array" ) )) # Ptr  |-> array)
  **  (IntArray.full array array_size input_l )
|--
  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (array_size < INT_MAX) ” 
  &&  “ (0 <= array_size) ” 
  &&  “ (data <> 0) ”
.

Definition p088_sort_array_partial_solve_wit_5_aux := 
forall (input_l: (@list Z)) (array_size: Z) (data: Z) (array: Z) ,
  “ (array_size = (Zlength (input_l))) ”
  &&  (IntArray.full data array_size input_l )
  **  (IntArray.full array array_size input_l )
|--
  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (array_size < INT_MAX) ” 
  &&  “ (0 <= array_size) ” 
  &&  “ (data <> 0) ” 
  &&  “ (array_size = (Zlength (input_l))) ”
  &&  (IntArray.full data array_size input_l )
  **  (IntArray.full array array_size input_l )
.

Definition p088_sort_array_partial_solve_wit_5 := p088_sort_array_partial_solve_wit_5_pure -> p088_sort_array_partial_solve_wit_5_aux.

Definition p088_sort_array_partial_solve_wit_6 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
|--
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (((array + (0 * sizeof(INT) ) )) # Int  |-> (Znth 0 input_l 0))
  **  (IntArray.missing_i array 0 0 array_size input_l )
.

Definition p088_sort_array_partial_solve_wit_7 := 
forall (input_l: (@list Z)) (array_size: Z) (array: Z) ,
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array array_size input_l )
|--
  “ (0 < array_size) ” 
  &&  “ (array_size = (Zlength (input_l))) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (((array + ((array_size - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (array_size - 1 ) input_l 0))
  **  (IntArray.missing_i array (array_size - 1 ) 0 array_size input_l )
.

Definition p088_sort_array_partial_solve_wit_8 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |-> (Znth i (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  (IntArray.missing_i data i 0 array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_partial_solve_wit_9 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (((array_size - 1 ) - i ) * sizeof(INT) ) )) # Int  |-> (Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0))
  **  (IntArray.missing_i data ((array_size - 1 ) - i ) 0 array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_partial_solve_wit_10 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data i 0 array_size (reverse_loop (array_size) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size input_l )
.

Definition p088_sort_array_partial_solve_wit_11 := 
forall (array_pre: Z) (input_l: (@list Z)) (data: Z) (out: Z) (sorted_l: (@list Z)) (i: Z) (array_size: Z) ,
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (IntArray.full data array_size (replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0)) ((reverse_loop (array_size) (i) (sorted_l)))) )
  **  (IntArray.full array_pre array_size input_l )
|--
  “ (i < (array_size ÷ 2 )) ” 
  &&  “ (0 < array_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size ÷ 2 )) ” 
  &&  “ (i < array_size) ” 
  &&  “ (0 <= ((array_size - 1 ) - i )) ” 
  &&  “ (((array_size - 1 ) - i ) < array_size) ” 
  &&  “ (array_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (((array_size - 1 ) - i ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data ((array_size - 1 ) - i ) 0 array_size (replace_Znth (i) ((Znth ((array_size - 1 ) - i ) (reverse_loop (array_size) (i) (sorted_l)) 0)) ((reverse_loop (array_size) (i) (sorted_l)))) )
  **  (IntArray.full array_pre array_size input_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p088_sort_array_safety_wit_1 : p088_sort_array_safety_wit_1.
Axiom proof_of_p088_sort_array_safety_wit_2 : p088_sort_array_safety_wit_2.
Axiom proof_of_p088_sort_array_safety_wit_3 : p088_sort_array_safety_wit_3.
Axiom proof_of_p088_sort_array_safety_wit_4 : p088_sort_array_safety_wit_4.
Axiom proof_of_p088_sort_array_safety_wit_5 : p088_sort_array_safety_wit_5.
Axiom proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Axiom proof_of_p088_sort_array_safety_wit_7 : p088_sort_array_safety_wit_7.
Axiom proof_of_p088_sort_array_safety_wit_8 : p088_sort_array_safety_wit_8.
Axiom proof_of_p088_sort_array_safety_wit_9 : p088_sort_array_safety_wit_9.
Axiom proof_of_p088_sort_array_safety_wit_10 : p088_sort_array_safety_wit_10.
Axiom proof_of_p088_sort_array_safety_wit_11 : p088_sort_array_safety_wit_11.
Axiom proof_of_p088_sort_array_safety_wit_12 : p088_sort_array_safety_wit_12.
Axiom proof_of_p088_sort_array_safety_wit_13 : p088_sort_array_safety_wit_13.
Axiom proof_of_p088_sort_array_safety_wit_14 : p088_sort_array_safety_wit_14.
Axiom proof_of_p088_sort_array_safety_wit_15 : p088_sort_array_safety_wit_15.
Axiom proof_of_p088_sort_array_safety_wit_16 : p088_sort_array_safety_wit_16.
Axiom proof_of_p088_sort_array_safety_wit_17 : p088_sort_array_safety_wit_17.
Axiom proof_of_p088_sort_array_safety_wit_18 : p088_sort_array_safety_wit_18.
Axiom proof_of_p088_sort_array_safety_wit_19 : p088_sort_array_safety_wit_19.
Axiom proof_of_p088_sort_array_safety_wit_20 : p088_sort_array_safety_wit_20.
Axiom proof_of_p088_sort_array_safety_wit_21 : p088_sort_array_safety_wit_21.
Axiom proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Axiom proof_of_p088_sort_array_entail_wit_2 : p088_sort_array_entail_wit_2.
Axiom proof_of_p088_sort_array_entail_wit_3 : p088_sort_array_entail_wit_3.
Axiom proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Axiom proof_of_p088_sort_array_entail_wit_5 : p088_sort_array_entail_wit_5.
Axiom proof_of_p088_sort_array_entail_wit_6 : p088_sort_array_entail_wit_6.
Axiom proof_of_p088_sort_array_entail_wit_7 : p088_sort_array_entail_wit_7.
Axiom proof_of_p088_sort_array_entail_wit_8 : p088_sort_array_entail_wit_8.
Axiom proof_of_p088_sort_array_entail_wit_9_1 : p088_sort_array_entail_wit_9_1.
Axiom proof_of_p088_sort_array_entail_wit_9_2 : p088_sort_array_entail_wit_9_2.
Axiom proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Axiom proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Axiom proof_of_p088_sort_array_partial_solve_wit_1 : p088_sort_array_partial_solve_wit_1.
Axiom proof_of_p088_sort_array_partial_solve_wit_2_pure : p088_sort_array_partial_solve_wit_2_pure.
Axiom proof_of_p088_sort_array_partial_solve_wit_2 : p088_sort_array_partial_solve_wit_2.
Axiom proof_of_p088_sort_array_partial_solve_wit_3 : p088_sort_array_partial_solve_wit_3.
Axiom proof_of_p088_sort_array_partial_solve_wit_4 : p088_sort_array_partial_solve_wit_4.
Axiom proof_of_p088_sort_array_partial_solve_wit_5_pure : p088_sort_array_partial_solve_wit_5_pure.
Axiom proof_of_p088_sort_array_partial_solve_wit_5 : p088_sort_array_partial_solve_wit_5.
Axiom proof_of_p088_sort_array_partial_solve_wit_6 : p088_sort_array_partial_solve_wit_6.
Axiom proof_of_p088_sort_array_partial_solve_wit_7 : p088_sort_array_partial_solve_wit_7.
Axiom proof_of_p088_sort_array_partial_solve_wit_8 : p088_sort_array_partial_solve_wit_8.
Axiom proof_of_p088_sort_array_partial_solve_wit_9 : p088_sort_array_partial_solve_wit_9.
Axiom proof_of_p088_sort_array_partial_solve_wit_10 : p088_sort_array_partial_solve_wit_10.
Axiom proof_of_p088_sort_array_partial_solve_wit_11 : p088_sort_array_partial_solve_wit_11.

End VC_Correct.
