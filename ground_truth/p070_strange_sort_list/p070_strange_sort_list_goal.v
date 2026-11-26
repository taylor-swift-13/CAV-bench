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
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 lst_size_pre )
  **  ((( &( "sorted" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p070_strange_sort_list_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg sorted 0 (i + 1 ) (app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p070_strange_sort_list_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (sorted <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) (PreH8 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p070_strange_sort_list_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (lst_size_pre = (Zlength (sorted_l)))) (PreH2 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation input_l sorted_l )) (PreH6 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (sorted <> 0)) (PreH10 : (0 <= lst_size_pre)) (PreH11 : (lst_size_pre < INT_MAX)) (PreH12 : (lst_size_pre = (Zlength (input_l)))) (PreH13 : (problem_70_pre input_l )) (PreH14 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p070_strange_sort_list_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p070_strange_sort_list_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p070_strange_sort_list_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p070_strange_sort_list_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p070_strange_sort_list_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p070_strange_sort_list_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) ”
.

Definition p070_strange_sort_list_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p070_strange_sort_list_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((lst_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (lst_size_pre - 1 )) ”
.

Definition p070_strange_sort_list_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p070_strange_sort_list_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p070_strange_sort_list_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((strange_output_prefix (lst_size_pre) (i) (sorted_l))) ((cons ((Znth (i ÷ 2 ) sorted_full_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p070_strange_sort_list_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((strange_output_prefix (lst_size_pre) (i) (sorted_l))) ((cons ((Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_full_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p070_strange_sort_list_entail_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) ,
  (IntArray.undef_full retval_3 lst_size_pre )
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (0 = (Zlength ((copy_prefix (0) (input_l))))) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.seg retval_3 0 0 (copy_prefix (0) (input_l)) )
  **  (IntArray.undef_seg retval_3 0 lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) ,
  TT && emp 
|--
  “ (0 = (Zlength ((copy_prefix (0) (input_l))))) ” 
  &&  “ ((copy_prefix (0) (input_l)) = (@nil Z)) ”
  &&  emp
).

Definition p070_strange_sort_list_entail_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) ,
  (0 = (Zlength ((copy_prefix (0) (input_l)))))
.

Definition p070_strange_sort_list_entail_wit_1_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) ,
  ((copy_prefix (0) (input_l)) = (@nil Z))
.

Definition p070_strange_sort_list_entail_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg sorted 0 (i + 1 ) (app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength ((copy_prefix ((i + 1 )) (input_l))))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 (i + 1 ) (copy_prefix ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  TT && emp 
|--
  “ ((i + 1 ) = (Zlength ((copy_prefix ((i + 1 )) (input_l))))) ” 
  &&  “ ((app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix ((i + 1 )) (input_l))) ”
  &&  emp
).

Definition p070_strange_sort_list_entail_wit_2_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((i + 1 ) = (Zlength ((copy_prefix ((i + 1 )) (input_l)))))
.

Definition p070_strange_sort_list_entail_wit_2_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((app ((copy_prefix (i) (input_l))) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix ((i + 1 )) (input_l)))
.

Definition p070_strange_sort_list_entail_wit_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg sorted i lst_size_pre )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ ((copy_prefix (lst_size_pre) (input_l)) = input_l) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
|--
  “ ((copy_prefix (lst_size_pre) (input_l)) = input_l) ”
  &&  (IntArray.seg sorted 0 lst_size_pre input_l )
).

Definition p070_strange_sort_list_entail_wit_3_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
|--
  “ ((copy_prefix (lst_size_pre) (input_l)) = input_l) ”
.

Definition p070_strange_sort_list_entail_wit_3_split_goal_spatial := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
|--
  (IntArray.seg sorted 0 lst_size_pre input_l )
.

Definition p070_strange_sort_list_entail_wit_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH3 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH4 : (sorted_int_list_by 1 sorted_l_2 )) (PreH5 : (Permutation input_l sorted_l_2 )) (PreH6 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (sorted <> 0)) (PreH10 : (0 <= lst_size_pre)) (PreH11 : (lst_size_pre < INT_MAX)) (PreH12 : (lst_size_pre = (Zlength (input_l)))) (PreH13 : (problem_70_pre input_l )) (PreH14 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  (IntArray.full sorted lst_size_pre sorted_full_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((0 < lst_size_pre) -> ((0 <= (0 ÷ 2 )) /\ ((0 ÷ 2 ) < lst_size_pre))) ” 
  &&  “ ((0 < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (0 ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (0 ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (0 = (Zlength ((strange_output_prefix (lst_size_pre) (0) (sorted_l))))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 0 (strange_output_prefix (lst_size_pre) (0) (sorted_l)) )
  **  (IntArray.undef_seg data 0 lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH3 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH4 : (sorted_int_list_by 1 sorted_l_2 )) (PreH5 : (Permutation input_l sorted_l_2 )) (PreH6 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (sorted <> 0)) (PreH10 : (0 <= lst_size_pre)) (PreH11 : (lst_size_pre < INT_MAX)) (PreH12 : (lst_size_pre = (Zlength (input_l)))) (PreH13 : (problem_70_pre input_l )) (PreH14 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  TT && emp 
|--
  “ (0 = (Zlength ((strange_output_prefix (lst_size_pre) (0) (sorted_l_2))))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ ((strange_output_prefix (lst_size_pre) (0) (sorted_l_2)) = (@nil Z)) ”
  &&  emp
).

Definition p070_strange_sort_list_entail_wit_4_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH3 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH4 : (sorted_int_list_by 1 sorted_l_2 )) (PreH5 : (Permutation input_l sorted_l_2 )) (PreH6 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (sorted <> 0)) (PreH10 : (0 <= lst_size_pre)) (PreH11 : (lst_size_pre < INT_MAX)) (PreH12 : (lst_size_pre = (Zlength (input_l)))) (PreH13 : (problem_70_pre input_l )) (PreH14 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  (0 = (Zlength ((strange_output_prefix (lst_size_pre) (0) (sorted_l_2)))))
.

Definition p070_strange_sort_list_entail_wit_4_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH3 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH4 : (sorted_int_list_by 1 sorted_l_2 )) (PreH5 : (Permutation input_l sorted_l_2 )) (PreH6 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (sorted <> 0)) (PreH10 : (0 <= lst_size_pre)) (PreH11 : (lst_size_pre < INT_MAX)) (PreH12 : (lst_size_pre = (Zlength (input_l)))) (PreH13 : (problem_70_pre input_l )) (PreH14 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  (lst_size_pre = (Zlength (sorted_l_2)))
.

Definition p070_strange_sort_list_entail_wit_4_split_goal_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH3 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH4 : (sorted_int_list_by 1 sorted_l_2 )) (PreH5 : (Permutation input_l sorted_l_2 )) (PreH6 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (sorted <> 0)) (PreH10 : (0 <= lst_size_pre)) (PreH11 : (lst_size_pre < INT_MAX)) (PreH12 : (lst_size_pre = (Zlength (input_l)))) (PreH13 : (problem_70_pre input_l )) (PreH14 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  ((strange_output_prefix (lst_size_pre) (0) (sorted_l_2)) = (@nil Z))
.

Definition p070_strange_sort_list_entail_wit_5_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ((cons ((Znth (i ÷ 2 ) sorted_full_l_2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_full_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((i + 1 ) ÷ 2 )) /\ (((i + 1 ) ÷ 2 ) < lst_size_pre))) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ ((i + 1 ) = (Zlength ((strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l))))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 (i + 1 ) (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  TT && emp 
|--
  “ ((i + 1 ) = (Zlength ((strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2))))) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((i + 1 ) ÷ 2 )) /\ (((i + 1 ) ÷ 2 ) < lst_size_pre))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ ((app ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ((cons ((Znth (i ÷ 2 ) sorted_full_l_2 0)) ((@nil Z))))) = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2))) ”
  &&  emp
).

Definition p070_strange_sort_list_entail_wit_5_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  ((i + 1 ) = (Zlength ((strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2)))))
.

Definition p070_strange_sort_list_entail_wit_5_1_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (((i + 1 ) < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) ) < lst_size_pre)))
.

Definition p070_strange_sort_list_entail_wit_5_1_split_goal_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (((i + 1 ) < lst_size_pre) -> ((0 <= ((i + 1 ) ÷ 2 )) /\ (((i + 1 ) ÷ 2 ) < lst_size_pre)))
.

Definition p070_strange_sort_list_entail_wit_5_1_split_goal_4 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (lst_size_pre = (Zlength (sorted_l_2)))
.

Definition p070_strange_sort_list_entail_wit_5_1_split_goal_5 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  ((app ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ((cons ((Znth (i ÷ 2 ) sorted_full_l_2 0)) ((@nil Z))))) = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2)))
.

Definition p070_strange_sort_list_entail_wit_5_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ((cons ((Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_full_l_2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_full_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((i + 1 ) ÷ 2 )) /\ (((i + 1 ) ÷ 2 ) < lst_size_pre))) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ ((i + 1 ) = (Zlength ((strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l))))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 (i + 1 ) (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  TT && emp 
|--
  “ ((i + 1 ) = (Zlength ((strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2))))) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (((i + 1 ) < lst_size_pre) -> ((0 <= ((i + 1 ) ÷ 2 )) /\ (((i + 1 ) ÷ 2 ) < lst_size_pre))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ ((app ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ((cons ((Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_full_l_2 0)) ((@nil Z))))) = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2))) ”
  &&  emp
).

Definition p070_strange_sort_list_entail_wit_5_2_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  ((i + 1 ) = (Zlength ((strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2)))))
.

Definition p070_strange_sort_list_entail_wit_5_2_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (((i + 1 ) < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - ((i + 1 ) ÷ 2 ) ) < lst_size_pre)))
.

Definition p070_strange_sort_list_entail_wit_5_2_split_goal_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (((i + 1 ) < lst_size_pre) -> ((0 <= ((i + 1 ) ÷ 2 )) /\ (((i + 1 ) ÷ 2 ) < lst_size_pre)))
.

Definition p070_strange_sort_list_entail_wit_5_2_split_goal_4 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  (lst_size_pre = (Zlength (sorted_l_2)))
.

Definition p070_strange_sort_list_entail_wit_5_2_split_goal_5 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l_2)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l_2)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l_2)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2)))))) ,
  ((app ((strange_output_prefix (lst_size_pre) (i) (sorted_l_2))) ((cons ((Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_full_l_2 0)) ((@nil Z))))) = (strange_output_prefix (lst_size_pre) ((i + 1 )) (sorted_l_2)))
.

Definition p070_strange_sort_list_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data_2: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data_2 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_70_spec input_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full data lst_size_pre output_l )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data_2: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  TT && emp 
|--
  “ (problem_70_spec input_l (strange_output_prefix (lst_size_pre) (i) (sorted_l)) ) ”
  &&  emp
).

Definition p070_strange_sort_list_return_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data_2: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  (problem_70_spec input_l (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
.

Definition p070_strange_sort_list_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (input_l)))) (PreH4 : (problem_70_pre input_l )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p070_strange_sort_list_partial_solve_wit_2_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (input_l)))) (PreH5 : (problem_70_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p070_strange_sort_list_partial_solve_wit_2_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (input_l)))) (PreH5 : (problem_70_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p070_strange_sort_list_partial_solve_wit_2 := p070_strange_sort_list_partial_solve_wit_2_pure -> p070_strange_sort_list_partial_solve_wit_2_aux.

Definition p070_strange_sort_list_partial_solve_wit_3_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_70_pre input_l )) ,
  ((( &( "sorted" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p070_strange_sort_list_partial_solve_wit_3_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_70_pre input_l )) ,
  (IntArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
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
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p070_strange_sort_list_partial_solve_wit_3 := p070_strange_sort_list_partial_solve_wit_3_pure -> p070_strange_sort_list_partial_solve_wit_3_aux.

Definition p070_strange_sort_list_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg sorted i lst_size_pre )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (i = (Zlength ((copy_prefix (i) (input_l))))) ”
  &&  (((lst_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg sorted i lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_70_pre input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (i = (Zlength ((copy_prefix (i) (input_l)))))) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
  **  (IntArray.undef_seg sorted i lst_size_pre )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (i = (Zlength ((copy_prefix (i) (input_l))))) ”
  &&  (((sorted + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg sorted (i + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 i (copy_prefix (i) (input_l)) )
.

Definition p070_strange_sort_list_partial_solve_wit_6_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (sorted <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) (PreH8 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p070_strange_sort_list_partial_solve_wit_6_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (sorted: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (sorted <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_70_pre input_l )) (PreH8 : ((copy_prefix (lst_size_pre) (input_l)) = input_l)) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
  **  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_70_pre input_l ) ” 
  &&  “ ((copy_prefix (lst_size_pre) (input_l)) = input_l) ”
  &&  (IntArray.seg sorted 0 lst_size_pre input_l )
  **  (IntArray.undef_seg sorted lst_size_pre lst_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full data lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_6 := p070_strange_sort_list_partial_solve_wit_6_pure -> p070_strange_sort_list_partial_solve_wit_6_aux.

Definition p070_strange_sort_list_partial_solve_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre))) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l))))) ”
  &&  (((sorted + ((i ÷ 2 ) * sizeof(INT)))) # Int  |-> (Znth (i ÷ 2 ) sorted_full_l 0))
  **  (IntArray.missing_i sorted (i ÷ 2 ) 0 lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre))) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l))))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
.

Definition p070_strange_sort_list_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre))) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l))))) ”
  &&  (((sorted + (((lst_size_pre - 1 ) - (i ÷ 2 ) ) * sizeof(INT)))) # Int  |-> (Znth ((lst_size_pre - 1 ) - (i ÷ 2 ) ) sorted_full_l 0))
  **  (IntArray.missing_i sorted ((lst_size_pre - 1 ) - (i ÷ 2 ) ) 0 lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
.

Definition p070_strange_sort_list_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (sorted <> 0)) (PreH6 : (0 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_l)))) (PreH10 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH11 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH15 : (0 <= i)) (PreH16 : (i <= lst_size_pre)) (PreH17 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH18 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH19 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre))) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l))))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
.

Definition p070_strange_sort_list_partial_solve_wit_11_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "sorted" ) )) # Ptr  |-> sorted)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ”
.

Definition p070_strange_sort_list_partial_solve_wit_11_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (sorted: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (sorted <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (lst_size_pre = (Zlength (sorted_l)))) (PreH9 : (lst_size_pre = (Zlength (sorted_full_l)))) (PreH10 : ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l)) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) (PreH13 : (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) )) (PreH14 : (0 <= i)) (PreH15 : (i <= lst_size_pre)) (PreH16 : ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre)))) (PreH17 : ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre)))) (PreH18 : (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l)))))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
  **  (IntArray.undef_seg data i lst_size_pre )
|--
  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (sorted <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (lst_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (problem_70_spec input_l (strange_output (lst_size_pre) (sorted_l)) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= (i ÷ 2 )) /\ ((i ÷ 2 ) < lst_size_pre))) ” 
  &&  “ ((i < lst_size_pre) -> ((0 <= ((lst_size_pre - 1 ) - (i ÷ 2 ) )) /\ (((lst_size_pre - 1 ) - (i ÷ 2 ) ) < lst_size_pre))) ” 
  &&  “ (i = (Zlength ((strange_output_prefix (lst_size_pre) (i) (sorted_l))))) ”
  &&  (IntArray.full sorted lst_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg data 0 i (strange_output_prefix (lst_size_pre) (i) (sorted_l)) )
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
Axiom proof_of_p070_strange_sort_list_entail_wit_1 : p070_strange_sort_list_entail_wit_1.
Axiom proof_of_p070_strange_sort_list_entail_wit_2 : p070_strange_sort_list_entail_wit_2.
Axiom proof_of_p070_strange_sort_list_entail_wit_3 : p070_strange_sort_list_entail_wit_3.
Axiom proof_of_p070_strange_sort_list_entail_wit_4 : p070_strange_sort_list_entail_wit_4.
Axiom proof_of_p070_strange_sort_list_entail_wit_5_1 : p070_strange_sort_list_entail_wit_5_1.
Axiom proof_of_p070_strange_sort_list_entail_wit_5_2 : p070_strange_sort_list_entail_wit_5_2.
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
