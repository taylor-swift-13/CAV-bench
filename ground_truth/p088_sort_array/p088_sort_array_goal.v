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
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= array_size_pre)) (PreH4 : (array_size_pre < INT_MAX)) (PreH5 : (array_size_pre = (Zlength (input_l)))) (PreH6 : (problem_88_pre input_l )) (PreH7 : (sort_array_input_range input_l )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_2 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= array_size_pre)) (PreH4 : (array_size_pre < INT_MAX)) (PreH5 : (array_size_pre = (Zlength (input_l)))) (PreH6 : (problem_88_pre input_l )) (PreH7 : (sort_array_input_range input_l )) ,
  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_3 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_4 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) array_size_pre )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p088_sort_array_safety_wit_5 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ ((((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p088_sort_array_safety_wit_6 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) )) ”
) \/
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) )) ”
).

Definition p088_sort_array_safety_wit_6_split_goal_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) <= INT_MAX) ”
.

Definition p088_sort_array_safety_wit_6_split_goal_2 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ ((INT_MIN) <= ((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) )) ”
.

Definition p088_sort_array_safety_wit_7 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ ((array_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (array_size_pre - 1 )) ”
.

Definition p088_sort_array_safety_wit_8 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_9 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p088_sort_array_safety_wit_10 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p088_sort_array_safety_wit_11 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_12 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : ((((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) % ( 2 ) ) = 0)) (PreH2 : (array_size_pre = (Zlength (sorted_l)))) (PreH3 : (sorted_int_list_by 1 sorted_l )) (PreH4 : (Permutation input_l sorted_l )) (PreH5 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH6 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 < array_size_pre)) (PreH10 : (array_size_pre < INT_MAX)) (PreH11 : (array_size_pre = (Zlength (input_l)))) (PreH12 : (problem_88_pre input_l )) (PreH13 : (sort_array_input_range input_l )) (PreH14 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p088_sort_array_safety_wit_13 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 < array_size_pre)) (PreH4 : (array_size_pre < INT_MAX)) (PreH5 : (array_size_pre = (Zlength (input_l)))) (PreH6 : (array_size_pre = (Zlength (sorted_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (sorted_int_list_by 1 sorted_l )) (PreH10 : (Permutation input_l sorted_l )) (PreH11 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH12 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= (array_size_pre ÷ 2 ))) (PreH15 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH17 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
|--
  “ ((array_size_pre <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p088_sort_array_safety_wit_14 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 < array_size_pre)) (PreH4 : (array_size_pre < INT_MAX)) (PreH5 : (array_size_pre = (Zlength (input_l)))) (PreH6 : (array_size_pre = (Zlength (sorted_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (sorted_int_list_by 1 sorted_l )) (PreH10 : (Permutation input_l sorted_l )) (PreH11 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH12 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= (array_size_pre ÷ 2 ))) (PreH15 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH17 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p088_sort_array_safety_wit_15 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ (((array_size_pre - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((array_size_pre - 1 ) - i )) ”
.

Definition p088_sort_array_safety_wit_16 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ ((array_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (array_size_pre - 1 )) ”
.

Definition p088_sort_array_safety_wit_17 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p088_sort_array_safety_wit_18 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l)))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ (((array_size_pre - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((array_size_pre - 1 ) - i )) ”
.

Definition p088_sort_array_safety_wit_19 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l)))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ ((array_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (array_size_pre - 1 )) ”
.

Definition p088_sort_array_safety_wit_20 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l)))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p088_sort_array_safety_wit_21 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (replace_Znth (((array_size_pre - 1 ) - i )) ((Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l)))))) )
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p088_sort_array_entail_wit_1 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (0 = (Zlength ((copy_prefix (0) (input_l))))) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg retval_2 0 0 (copy_prefix (0) (input_l)) )
  **  (IntArray.undef_seg retval_2 0 array_size_pre )
) \/
(
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  TT && emp 
|--
  “ (0 = (Zlength ((copy_prefix (0) (input_l))))) ” 
  &&  “ ((copy_prefix (0) (input_l)) = (@nil Z)) ”
  &&  emp
).

Definition p088_sort_array_entail_wit_1_split_goal_1 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (0 = (Zlength ((copy_prefix (0) (input_l)))))
.

Definition p088_sort_array_entail_wit_1_split_goal_2 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  ((copy_prefix (0) (input_l)) = (@nil Z))
.

Definition p088_sort_array_entail_wit_2 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) array_size_pre )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= array_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength ((copy_prefix ((i + 1 )) (input_l))))) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (copy_prefix ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg data (i + 1 ) array_size_pre )
) \/
(
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  TT && emp 
|--
  “ ((i + 1 ) = (Zlength ((copy_prefix ((i + 1 )) (input_l))))) ” 
  &&  “ ((app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix ((i + 1 )) (input_l))) ”
  &&  emp
).

Definition p088_sort_array_entail_wit_2_split_goal_1 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((i + 1 ) = (Zlength ((copy_prefix ((i + 1 )) (input_l)))))
.

Definition p088_sort_array_entail_wit_2_split_goal_2 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix ((i + 1 )) (input_l)))
.

Definition p088_sort_array_entail_wit_3 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg data 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg data i array_size_pre )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ ((copy_prefix (array_size_pre) (input_l)) = input_l) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  (IntArray.full data array_size_pre input_l )
) \/
(
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  TT && emp 
|--
  “ ((copy_prefix (array_size_pre) (input_l)) = input_l) ” 
  &&  “ ((copy_prefix (i) (input_l)) = input_l) ”
  &&  emp
).

Definition p088_sort_array_entail_wit_3_split_goal_1 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((copy_prefix (array_size_pre) (input_l)) = input_l)
.

Definition p088_sort_array_entail_wit_3_split_goal_2 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((copy_prefix (i) (input_l)) = input_l)
.

Definition p088_sort_array_entail_wit_4 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted_l_2: (@list Z)) (PreH1 : ((((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) % ( 2 ) ) = 0)) (PreH2 : (array_size_pre = (Zlength (sorted_l_2)))) (PreH3 : (sorted_int_list_by 1 sorted_l_2 )) (PreH4 : (Permutation input_l sorted_l_2 )) (PreH5 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l_2 ))) (PreH6 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l_2)) ))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 < array_size_pre)) (PreH10 : (array_size_pre < INT_MAX)) (PreH11 : (array_size_pre = (Zlength (input_l)))) (PreH12 : (problem_88_pre input_l )) (PreH13 : (sort_array_input_range input_l )) (PreH14 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (array_size_pre ÷ 2 )) ” 
  &&  “ ((0 < (array_size_pre ÷ 2 )) -> ((0 <= 0) /\ (0 < array_size_pre))) ” 
  &&  “ ((0 < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - 0 )) /\ (((array_size_pre - 1 ) - 0 ) < array_size_pre))) ” 
  &&  “ (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (0) (sorted_l))))) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (0) (sorted_l)) )
) \/
(
forall (array_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted_l_2: (@list Z)) (PreH1 : ((((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) % ( 2 ) ) = 0)) (PreH2 : (array_size_pre = (Zlength (sorted_l_2)))) (PreH3 : (sorted_int_list_by 1 sorted_l_2 )) (PreH4 : (Permutation input_l sorted_l_2 )) (PreH5 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l_2 ))) (PreH6 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l_2)) ))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 < array_size_pre)) (PreH10 : (array_size_pre < INT_MAX)) (PreH11 : (array_size_pre = (Zlength (input_l)))) (PreH12 : (problem_88_pre input_l )) (PreH13 : (sort_array_input_range input_l )) (PreH14 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  TT && emp 
|--
  EX (sorted_l: (@list Z)) ,
  “ (sorted_l_2 = (reverse_loop ((Zlength (sorted_l_2))) (0) (sorted_l))) ” 
  &&  “ ((Zlength (sorted_l_2)) = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (copy_prefix (array_size_pre) (input_l)) sorted_l ) ” 
  &&  “ (problem_88_spec (copy_prefix (array_size_pre) (input_l)) (reverse_loop ((Zlength (sorted_l_2))) (((Zlength (sorted_l_2)) ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) ((copy_prefix (array_size_pre) (input_l))) (0)) + (Znth (((Zlength (sorted_l_2)) - 1 )) ((copy_prefix (array_size_pre) (input_l))) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((Zlength (sorted_l_2)) ÷ 2 )) ” 
  &&  “ ((0 < ((Zlength (sorted_l_2)) ÷ 2 )) -> ((0 <= 0) /\ (0 < (Zlength (sorted_l_2))))) ” 
  &&  “ ((0 < ((Zlength (sorted_l_2)) ÷ 2 )) -> ((0 <= (((Zlength (sorted_l_2)) - 1 ) - 0 )) /\ ((((Zlength (sorted_l_2)) - 1 ) - 0 ) < (Zlength (sorted_l_2))))) ” 
  &&  “ ((Zlength (sorted_l_2)) = (Zlength ((reverse_loop ((Zlength (sorted_l_2))) (0) (sorted_l))))) ”
  &&  emp
).

Definition p088_sort_array_entail_wit_5 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l_2)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l_2 )) (PreH11 : (Permutation input_l sorted_l_2 )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l_2)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l_2)))))) ,
  (IntArray.full data array_size_pre (replace_Znth (((array_size_pre - 1 ) - i )) ((Znth i (reverse_loop (array_size_pre) (i) (sorted_l_2)) 0)) ((replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l_2)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l_2)))))) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (array_size_pre ÷ 2 )) ” 
  &&  “ (((i + 1 ) < (array_size_pre ÷ 2 )) -> ((0 <= (i + 1 )) /\ ((i + 1 ) < array_size_pre))) ” 
  &&  “ (((i + 1 ) < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - (i + 1 ) )) /\ (((array_size_pre - 1 ) - (i + 1 ) ) < array_size_pre))) ” 
  &&  “ (array_size_pre = (Zlength ((reverse_loop (array_size_pre) ((i + 1 )) (sorted_l))))) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) ((i + 1 )) (sorted_l)) )
) \/
(
forall (array_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l_2)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l_2 )) (PreH11 : (Permutation input_l sorted_l_2 )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l_2)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l_2)))))) ,
  TT && emp 
|--
  EX (sorted_l: (@list Z)) ,
  “ ((replace_Znth ((((Zlength (input_l)) - 1 ) - i )) ((Znth i (reverse_loop ((Zlength (input_l))) (i) (sorted_l_2)) 0)) ((replace_Znth (i) ((Znth (((Zlength (input_l)) - 1 ) - i ) (reverse_loop ((Zlength (input_l))) (i) (sorted_l_2)) 0)) ((reverse_loop ((Zlength (input_l))) (i) (sorted_l_2)))))) = (reverse_loop ((Zlength (input_l))) ((i + 1 )) (sorted_l))) ” 
  &&  “ ((Zlength (input_l)) = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop ((Zlength (input_l))) (((Zlength (input_l)) ÷ 2 )) (sorted_l)) ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((Zlength (input_l)) ÷ 2 )) ” 
  &&  “ (((i + 1 ) < ((Zlength (input_l)) ÷ 2 )) -> ((0 <= (i + 1 )) /\ ((i + 1 ) < (Zlength (input_l))))) ” 
  &&  “ (((i + 1 ) < ((Zlength (input_l)) ÷ 2 )) -> ((0 <= (((Zlength (input_l)) - 1 ) - (i + 1 ) )) /\ ((((Zlength (input_l)) - 1 ) - (i + 1 ) ) < (Zlength (input_l))))) ” 
  &&  “ ((Zlength (input_l)) = (Zlength ((reverse_loop ((Zlength (input_l))) ((i + 1 )) (sorted_l))))) ”
  &&  emp
).

Definition p088_sort_array_return_wit_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data_2: Z) (out: Z) (PreH1 : (i >= (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full data_2 array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre output_l )
.

Definition p088_sort_array_return_wit_2 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (out: Z) (data_2: Z) (sorted_l: (@list Z)) (PreH1 : ((((Znth 0 input_l 0) + (Znth (array_size_pre - 1 ) input_l 0) ) % ( 2 ) ) <> 0)) (PreH2 : (array_size_pre = (Zlength (sorted_l)))) (PreH3 : (sorted_int_list_by 1 sorted_l )) (PreH4 : (Permutation input_l sorted_l )) (PreH5 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH6 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 < array_size_pre)) (PreH10 : (array_size_pre < INT_MAX)) (PreH11 : (array_size_pre = (Zlength (input_l)))) (PreH12 : (problem_88_pre input_l )) (PreH13 : (sort_array_input_range input_l )) (PreH14 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data_2 array_size_pre sorted_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre output_l )
.

Definition p088_sort_array_return_wit_3 := 
(
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (IntArray.undef_full retval_2 array_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_88_spec input_l output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre output_l )
) \/
(
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (IntArray.undef_full retval_2 array_size_pre )
|--
  “ (problem_88_spec input_l (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p088_sort_array_return_wit_3_split_goal_1 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (IntArray.undef_full retval_2 array_size_pre )
|--
  “ (problem_88_spec input_l (@nil Z) ) ”
.

Definition p088_sort_array_return_wit_3_split_goal_2 := 
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (IntArray.undef_full retval_2 array_size_pre )
|--
  “ (0 = (Zlength ((@nil Z)))) ”
.

Definition p088_sort_array_return_wit_3_split_goal_spatial := 
forall (array_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (array_size_pre = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) ,
  (IntArray.undef_full retval_2 array_size_pre )
|--
  TT && emp 
.

Definition p088_sort_array_partial_solve_wit_1 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= array_size_pre)) (PreH2 : (array_size_pre < INT_MAX)) (PreH3 : (array_size_pre = (Zlength (input_l)))) (PreH4 : (problem_88_pre input_l )) (PreH5 : (sort_array_input_range input_l )) ,
  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ”
  &&  (IntArray.full array_pre array_size_pre input_l )
.

Definition p088_sort_array_partial_solve_wit_2_pure := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= array_size_pre)) (PreH3 : (array_size_pre < INT_MAX)) (PreH4 : (array_size_pre = (Zlength (input_l)))) (PreH5 : (problem_88_pre input_l )) (PreH6 : (sort_array_input_range input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
|--
  “ (array_size_pre >= 0) ” 
  &&  “ (array_size_pre < INT_MAX) ”
.

Definition p088_sort_array_partial_solve_wit_2_aux := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= array_size_pre)) (PreH3 : (array_size_pre < INT_MAX)) (PreH4 : (array_size_pre = (Zlength (input_l)))) (PreH5 : (problem_88_pre input_l )) (PreH6 : (sort_array_input_range input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full array_pre array_size_pre input_l )
.

Definition p088_sort_array_partial_solve_wit_2 := p088_sort_array_partial_solve_wit_2_pure -> p088_sort_array_partial_solve_wit_2_aux.

Definition p088_sort_array_partial_solve_wit_3 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg data 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg data i array_size_pre )
|--
  “ (i < array_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size_pre) ” 
  &&  “ (i = (Zlength ((copy_prefix (i) (input_l))))) ”
  &&  (((array_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i array_pre i 0 array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg data 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg data i array_size_pre )
.

Definition p088_sort_array_partial_solve_wit_4 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (data: Z) (out: Z) (PreH1 : (i < array_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (problem_88_pre input_l )) (PreH8 : (sort_array_input_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= array_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg data 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg data i array_size_pre )
|--
  “ (i < array_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= array_size_pre) ” 
  &&  “ (i = (Zlength ((copy_prefix (i) (input_l))))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) array_size_pre )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.seg data 0 i (copy_prefix (i) (input_l)) )
.

Definition p088_sort_array_partial_solve_wit_5_pure := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (t_v: Z) (out: Z) (data: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 < array_size_pre)) (PreH4 : (array_size_pre < INT_MAX)) (PreH5 : (array_size_pre = (Zlength (input_l)))) (PreH6 : (problem_88_pre input_l )) (PreH7 : (sort_array_input_range input_l )) (PreH8 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  ((( &( "array" ) )) # Ptr  |-> array_pre)
  **  ((( &( "array_size" ) )) # Int  |-> array_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  ((( &( "i" ) )) # Int  |-> array_size_pre)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  (IntArray.full data array_size_pre input_l )
|--
  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (sort_array_input_range input_l ) ”
.

Definition p088_sort_array_partial_solve_wit_5_aux := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 < array_size_pre)) (PreH4 : (array_size_pre < INT_MAX)) (PreH5 : (array_size_pre = (Zlength (input_l)))) (PreH6 : (problem_88_pre input_l )) (PreH7 : (sort_array_input_range input_l )) (PreH8 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full data array_size_pre input_l )
|--
  “ (data <> 0) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ ((copy_prefix (array_size_pre) (input_l)) = input_l) ”
  &&  (IntArray.full data array_size_pre input_l )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
.

Definition p088_sort_array_partial_solve_wit_5 := p088_sort_array_partial_solve_wit_5_pure -> p088_sort_array_partial_solve_wit_5_aux.

Definition p088_sort_array_partial_solve_wit_6 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full data array_size_pre sorted_l )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l )) ” 
  &&  “ (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ ((copy_prefix (array_size_pre) (input_l)) = input_l) ”
  &&  (((array_pre + (0 * sizeof(INT)))) # Int  |-> (Znth 0 input_l 0))
  **  (IntArray.missing_i array_pre 0 0 array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
.

Definition p088_sort_array_partial_solve_wit_7 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted_l: (@list Z)) (PreH1 : (array_size_pre = (Zlength (sorted_l)))) (PreH2 : (sorted_int_list_by 1 sorted_l )) (PreH3 : (Permutation input_l sorted_l )) (PreH4 : (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l ))) (PreH5 : (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 < array_size_pre)) (PreH9 : (array_size_pre < INT_MAX)) (PreH10 : (array_size_pre = (Zlength (input_l)))) (PreH11 : (problem_88_pre input_l )) (PreH12 : (sort_array_input_range input_l )) (PreH13 : ((copy_prefix (array_size_pre) (input_l)) = input_l)) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (((array_size_pre = 0) \/ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) <> 0)) -> (problem_88_spec input_l sorted_l )) ” 
  &&  “ (((0 < array_size_pre) /\ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) -> (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ ((copy_prefix (array_size_pre) (input_l)) = input_l) ”
  &&  (((array_pre + ((array_size_pre - 1 ) * sizeof(INT)))) # Int  |-> (Znth (array_size_pre - 1 ) input_l 0))
  **  (IntArray.missing_i array_pre (array_size_pre - 1 ) 0 array_size_pre input_l )
  **  (IntArray.full data array_size_pre sorted_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
.

Definition p088_sort_array_partial_solve_wit_8 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
  **  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
|--
  “ (i < (array_size_pre ÷ 2 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size_pre ÷ 2 )) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre))) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre))) ” 
  &&  “ (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l))))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |-> (Znth i (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
  **  (IntArray.missing_i data i 0 array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
.

Definition p088_sort_array_partial_solve_wit_9 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  “ (i < (array_size_pre ÷ 2 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size_pre ÷ 2 )) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre))) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre))) ” 
  &&  “ (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l))))) ”
  &&  (((data + (((array_size_pre - 1 ) - i ) * sizeof(INT)))) # Int  |-> (Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0))
  **  (IntArray.missing_i data ((array_size_pre - 1 ) - i ) 0 array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
.

Definition p088_sort_array_partial_solve_wit_10 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  “ (i < (array_size_pre ÷ 2 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size_pre ÷ 2 )) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre))) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre))) ” 
  &&  “ (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l))))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data i 0 array_size_pre (reverse_loop (array_size_pre) (i) (sorted_l)) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
.

Definition p088_sort_array_partial_solve_wit_11 := 
forall (array_size_pre: Z) (array_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (out: Z) (PreH1 : (i < (array_size_pre ÷ 2 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 < array_size_pre)) (PreH5 : (array_size_pre < INT_MAX)) (PreH6 : (array_size_pre = (Zlength (input_l)))) (PreH7 : (array_size_pre = (Zlength (sorted_l)))) (PreH8 : (problem_88_pre input_l )) (PreH9 : (sort_array_input_range input_l )) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : (Permutation input_l sorted_l )) (PreH12 : (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) )) (PreH13 : ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= (array_size_pre ÷ 2 ))) (PreH16 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre)))) (PreH17 : ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre)))) (PreH18 : (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full data array_size_pre (replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l)))) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
|--
  “ (i < (array_size_pre ÷ 2 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < array_size_pre) ” 
  &&  “ (array_size_pre < INT_MAX) ” 
  &&  “ (array_size_pre = (Zlength (input_l))) ” 
  &&  “ (array_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_88_pre input_l ) ” 
  &&  “ (sort_array_input_range input_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_88_spec input_l (reverse_loop (array_size_pre) ((array_size_pre ÷ 2 )) (sorted_l)) ) ” 
  &&  “ ((((Znth (0) (input_l) (0)) + (Znth ((array_size_pre - 1 )) (input_l) (0)) ) % ( 2 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (array_size_pre ÷ 2 )) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= i) /\ (i < array_size_pre))) ” 
  &&  “ ((i < (array_size_pre ÷ 2 )) -> ((0 <= ((array_size_pre - 1 ) - i )) /\ (((array_size_pre - 1 ) - i ) < array_size_pre))) ” 
  &&  “ (array_size_pre = (Zlength ((reverse_loop (array_size_pre) (i) (sorted_l))))) ”
  &&  (((data + (((array_size_pre - 1 ) - i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data ((array_size_pre - 1 ) - i ) 0 array_size_pre (replace_Znth (i) ((Znth ((array_size_pre - 1 ) - i ) (reverse_loop (array_size_pre) (i) (sorted_l)) 0)) ((reverse_loop (array_size_pre) (i) (sorted_l)))) )
  **  (IntArray.full array_pre array_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> array_size_pre)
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
Axiom proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Axiom proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Axiom proof_of_p088_sort_array_return_wit_3 : p088_sort_array_return_wit_3.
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
