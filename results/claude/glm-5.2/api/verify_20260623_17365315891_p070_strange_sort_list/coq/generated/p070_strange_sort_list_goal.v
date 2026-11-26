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
Require Import p070_strange_sort_list.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p070_strange_sort_list -----*)

Definition p070_strange_sort_list_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 lst_size_pre )
  **  ((( &( "sorted" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p070_strange_sort_list_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (l_copied: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied) ”
  &&  (IntArray.seg sorted 0 (i + 1 ) (app (l_copied) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p070_strange_sort_list_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (i: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p070_strange_sort_list_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (i: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ”
  &&  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p070_strange_sort_list_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (lst_size_pre = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ False ”
.

Definition p070_strange_sort_list_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p070_strange_sort_list_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p070_strange_sort_list_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p070_strange_sort_list_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p070_strange_sort_list_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p070_strange_sort_list_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) ”
.

Definition p070_strange_sort_list_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p070_strange_sort_list_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((lst_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (lst_size_pre - 1 )) ”
.

Definition p070_strange_sort_list_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p070_strange_sort_list_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p070_strange_sort_list_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (l_output) ((cons ((Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p070_strange_sort_list_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (l_output) ((cons ((Znth (i ÷ 2 ) sorted_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p070_strange_sort_list_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.undef_full retval_3 lst_size_pre )
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  EX (l_copied: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (0 = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (0) (input_l)) = l_copied) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg retval_3 0 0 l_copied )
  **  (IntArray.undef_seg retval_3 0 lst_size_pre )
  **  (IntArray.undef_full retval_2 lst_size_pre )
.

Definition p070_strange_sort_list_entail_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (l_copied_2: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied_2))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied_2) ”
  &&  (IntArray.seg sorted 0 (i + 1 ) (app (l_copied_2) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
|--
  EX (l_copied: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ ((i + 1 ) = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) ((i + 1 )) (input_l)) = l_copied) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 (i + 1 ) l_copied )
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_entail_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (l_copied: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 i l_copied )
  **  (IntArray.undef_seg sorted i lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_entail_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (i: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) ,
  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) ) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
|--
  EX (sorted_l: (@list Z)) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_entail_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (i: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l_2 )
  **  (IntArray.undef_full data lst_size_pre )
|--
  (EX (rem: Z)  (half: Z)  (l_output: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (0) (sorted_l))) ” 
  &&  “ (half = (0 ÷ 2 )) ” 
  &&  “ (rem = (0 % ( 2 ) )) ” 
  &&  “ (0 = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 0 l_output )
  **  (IntArray.undef_seg data 0 lst_size_pre ))
  ||
  (EX (rem: Z)  (half: Z)  (l_output: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (0) (sorted_l))) ” 
  &&  “ (half = (0 ÷ 2 )) ” 
  &&  “ (rem = (0 % ( 2 ) )) ” 
  &&  “ (0 = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (lst_size_pre = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 0 l_output )
  **  (IntArray.undef_seg data 0 lst_size_pre ))
.

Definition p070_strange_sort_list_entail_wit_6_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem_2: Z) (half_2: Z) (l_output_2: (@list Z)) (sorted_l_2: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) ) ” 
  &&  “ (i = (Zlength (l_output_2))) ” 
  &&  “ (l_output_2 = (strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ” 
  &&  “ (half_2 = (i ÷ 2 )) ” 
  &&  “ (rem_2 = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half_2 ) + rem_2 )) ” 
  &&  “ (0 <= rem_2) ” 
  &&  “ (rem_2 < 2) ” 
  &&  “ (0 <= half_2) ” 
  &&  “ (half_2 < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half_2 )) ” 
  &&  “ (((lst_size_pre - 1 ) - half_2 ) < lst_size_pre) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (l_output_2) ((cons ((Znth (i ÷ 2 ) sorted_l_2 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  (EX (rem: Z)  (half: Z)  (l_output: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ ((i + 1 ) = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l))) ” 
  &&  “ (half = ((i + 1 ) ÷ 2 )) ” 
  &&  “ (rem = ((i + 1 ) % ( 2 ) )) ” 
  &&  “ ((i + 1 ) = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 (i + 1 ) l_output )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre ))
  ||
  (EX (rem: Z)  (half: Z)  (l_output: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ ((i + 1 ) = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l))) ” 
  &&  “ (half = ((i + 1 ) ÷ 2 )) ” 
  &&  “ (rem = ((i + 1 ) % ( 2 ) )) ” 
  &&  “ ((i + 1 ) = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (lst_size_pre = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 (i + 1 ) l_output )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre ))
.

Definition p070_strange_sort_list_entail_wit_6_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem_2: Z) (half_2: Z) (l_output_2: (@list Z)) (sorted_l_2: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) ) ” 
  &&  “ (i = (Zlength (l_output_2))) ” 
  &&  “ (l_output_2 = (strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ” 
  &&  “ (half_2 = (i ÷ 2 )) ” 
  &&  “ (rem_2 = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half_2 ) + rem_2 )) ” 
  &&  “ (0 <= rem_2) ” 
  &&  “ (rem_2 < 2) ” 
  &&  “ (0 <= half_2) ” 
  &&  “ (half_2 < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half_2 )) ” 
  &&  “ (((lst_size_pre - 1 ) - half_2 ) < lst_size_pre) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (l_output_2) ((cons ((Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_l_2 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  (EX (rem: Z)  (half: Z)  (l_output: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ ((i + 1 ) = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l))) ” 
  &&  “ (half = ((i + 1 ) ÷ 2 )) ” 
  &&  “ (rem = ((i + 1 ) % ( 2 ) )) ” 
  &&  “ ((i + 1 ) = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 (i + 1 ) l_output )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre ))
  ||
  (EX (rem: Z)  (half: Z)  (l_output: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ ((i + 1 ) = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l))) ” 
  &&  “ (half = ((i + 1 ) ÷ 2 )) ” 
  &&  “ (rem = ((i + 1 ) % ( 2 ) )) ” 
  &&  “ ((i + 1 ) = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (lst_size_pre = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 (i + 1 ) l_output )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre ))
.

Definition p070_strange_sort_list_entail_wit_7_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l_2: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l_2 )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  EX (output_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (output_l = (strange_output (lst_size_pre) (sorted_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.full data lst_size_pre output_l )
.

Definition p070_strange_sort_list_entail_wit_7_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l_2: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (lst_size_pre = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l_2 )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  EX (output_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (output_l = (strange_output (lst_size_pre) (sorted_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.full data lst_size_pre output_l )
.

Definition p070_strange_sort_list_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_l_2: (@list Z)) (sorted: Z) (data_2: Z) (out: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (output_l_2))) ” 
  &&  “ (output_l_2 = (strange_output (lst_size_pre) (sorted_l))) ” 
  &&  “ (problem_70_spec input_l output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full data_2 lst_size_pre output_l_2 )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full data lst_size_pre output_l )
.

Definition p070_strange_sort_list_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p070_strange_sort_list_partial_solve_wit_2_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p070_strange_sort_list_partial_solve_wit_2_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p070_strange_sort_list_partial_solve_wit_2 := p070_strange_sort_list_partial_solve_wit_2_pure -> p070_strange_sort_list_partial_solve_wit_2_aux.

Definition p070_strange_sort_list_partial_solve_wit_3_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((( &( "sorted" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p070_strange_sort_list_partial_solve_wit_3_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p070_strange_sort_list_partial_solve_wit_3 := p070_strange_sort_list_partial_solve_wit_3_pure -> p070_strange_sort_list_partial_solve_wit_3_aux.

Definition p070_strange_sort_list_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (l_copied: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 i l_copied )
  **  (IntArray.undef_seg sorted i lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.seg sorted 0 i l_copied )
  **  (IntArray.undef_seg sorted i lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (l_copied: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.seg sorted 0 i l_copied )
  **  (IntArray.undef_seg sorted i lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (i = (Zlength (l_copied))) ” 
  &&  “ ((sublist (0) (i) (input_l)) = l_copied) ”
  &&  (((sorted + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.seg sorted 0 i l_copied )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_6_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (i: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p070_strange_sort_list_partial_solve_wit_6_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (i: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_6 := p070_strange_sort_list_partial_solve_wit_6_pure -> p070_strange_sort_list_partial_solve_wit_6_aux.

Definition p070_strange_sort_list_partial_solve_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (((sorted + ((i ÷ 2 ) * sizeof(INT) ) )) # Int  |-> (Znth (i ÷ 2 ) sorted_l 0))
  **  (IntArray.missing_i sorted (i ÷ 2 ) 0 lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i l_output )
.

Definition p070_strange_sort_list_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (((sorted + (((lst_size_pre - 1 ) - (i ÷ 2 ) ) * sizeof(INT) ) )) # Int  |-> (Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_l 0))
  **  (IntArray.missing_i sorted ((lst_size_pre - 1 ) - (i ÷ 2 ) ) 0 lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (rem: Z) (half: Z) (l_output: (@list Z)) (sorted_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i l_output )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (i = (Zlength (l_output))) ” 
  &&  “ (l_output = (strange_output_prefix (lst_size_pre) (i) (sorted_l))) ” 
  &&  “ (half = (i ÷ 2 )) ” 
  &&  “ (rem = (i % ( 2 ) )) ” 
  &&  “ (i = ((2 * half ) + rem )) ” 
  &&  “ (0 <= rem) ” 
  &&  “ (rem < 2) ” 
  &&  “ (0 <= half) ” 
  &&  “ (half < lst_size_pre) ” 
  &&  “ (0 <= ((lst_size_pre - 1 ) - half )) ” 
  &&  “ (((lst_size_pre - 1 ) - half ) < lst_size_pre) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i l_output )
.

Definition p070_strange_sort_list_partial_solve_wit_11_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (output_l = (strange_output (lst_size_pre) (sorted_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.full data lst_size_pre output_l )
|--
  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ”
.

Definition p070_strange_sort_list_partial_solve_wit_11_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) ,
  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (output_l = (strange_output (lst_size_pre) (sorted_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_l )
  **  (IntArray.full data lst_size_pre output_l )
|--
  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (output_l = (strange_output (lst_size_pre) (sorted_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  (IntArray.full sorted lst_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full data lst_size_pre output_l )
.

Definition p070_strange_sort_list_partial_solve_wit_11 := p070_strange_sort_list_partial_solve_wit_11_pure -> p070_strange_sort_list_partial_solve_wit_11_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p070_strange_sort_list_safety_wit_1 : p070_strange_sort_list_safety_wit_1.
Axiom proof_of_p070_strange_sort_list_safety_wit_2 : p070_strange_sort_list_safety_wit_2.
Axiom proof_of_p070_strange_sort_list_safety_wit_3 : p070_strange_sort_list_safety_wit_3.
Axiom proof_of_p070_strange_sort_list_safety_wit_4 : p070_strange_sort_list_safety_wit_4.
Axiom proof_of_p070_strange_sort_list_safety_wit_5 : p070_strange_sort_list_safety_wit_5.
Axiom proof_of_p070_strange_sort_list_safety_wit_6 : p070_strange_sort_list_safety_wit_6.
Axiom proof_of_p070_strange_sort_list_safety_wit_7 : p070_strange_sort_list_safety_wit_7.
Axiom proof_of_p070_strange_sort_list_safety_wit_8 : p070_strange_sort_list_safety_wit_8.
Axiom proof_of_p070_strange_sort_list_safety_wit_9 : p070_strange_sort_list_safety_wit_9.
Axiom proof_of_p070_strange_sort_list_safety_wit_10 : p070_strange_sort_list_safety_wit_10.
Axiom proof_of_p070_strange_sort_list_safety_wit_11 : p070_strange_sort_list_safety_wit_11.
Axiom proof_of_p070_strange_sort_list_safety_wit_12 : p070_strange_sort_list_safety_wit_12.
Axiom proof_of_p070_strange_sort_list_safety_wit_13 : p070_strange_sort_list_safety_wit_13.
Axiom proof_of_p070_strange_sort_list_safety_wit_14 : p070_strange_sort_list_safety_wit_14.
Axiom proof_of_p070_strange_sort_list_safety_wit_15 : p070_strange_sort_list_safety_wit_15.
Axiom proof_of_p070_strange_sort_list_safety_wit_16 : p070_strange_sort_list_safety_wit_16.
Axiom proof_of_p070_strange_sort_list_safety_wit_17 : p070_strange_sort_list_safety_wit_17.
Axiom proof_of_p070_strange_sort_list_entail_wit_1 : p070_strange_sort_list_entail_wit_1.
Axiom proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Axiom proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Axiom proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Axiom proof_of_p070_strange_sort_list_entail_wit_5 : p070_strange_sort_list_entail_wit_5.
Axiom proof_of_p070_strange_sort_list_entail_wit_6_1 : p070_strange_sort_list_entail_wit_6_1.
Axiom proof_of_p070_strange_sort_list_entail_wit_6_2 : p070_strange_sort_list_entail_wit_6_2.
Axiom proof_of_p070_strange_sort_list_entail_wit_7_1 : p070_strange_sort_list_entail_wit_7_1.
Axiom proof_of_p070_strange_sort_list_entail_wit_7_2 : p070_strange_sort_list_entail_wit_7_2.
Axiom proof_of_p070_strange_sort_list_return_wit_1 : p070_strange_sort_list_return_wit_1.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_1 : p070_strange_sort_list_partial_solve_wit_1.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_2_pure : p070_strange_sort_list_partial_solve_wit_2_pure.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_2 : p070_strange_sort_list_partial_solve_wit_2.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_3_pure : p070_strange_sort_list_partial_solve_wit_3_pure.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_3 : p070_strange_sort_list_partial_solve_wit_3.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_4 : p070_strange_sort_list_partial_solve_wit_4.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_5 : p070_strange_sort_list_partial_solve_wit_5.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_6_pure : p070_strange_sort_list_partial_solve_wit_6_pure.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_6 : p070_strange_sort_list_partial_solve_wit_6.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_7 : p070_strange_sort_list_partial_solve_wit_7.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_8 : p070_strange_sort_list_partial_solve_wit_8.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_9 : p070_strange_sort_list_partial_solve_wit_9.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_10 : p070_strange_sort_list_partial_solve_wit_10.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_11_pure : p070_strange_sort_list_partial_solve_wit_11_pure.
Axiom proof_of_p070_strange_sort_list_partial_solve_wit_11 : p070_strange_sort_list_partial_solve_wit_11.

End VC_Correct.
