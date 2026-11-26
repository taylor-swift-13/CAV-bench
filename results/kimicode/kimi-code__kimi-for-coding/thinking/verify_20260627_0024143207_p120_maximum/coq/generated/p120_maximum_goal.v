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
Require Import p120_maximum.
From SimpleC.EE.CAV.verify_20260627_0024143207_p120_maximum Require Import p120_maximum_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p120_maximum -----*)

Definition p120_maximum_safety_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (k_pre <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (k_pre <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.undef_full retval_2 0 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_6 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (k_pre > 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 arr_size_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_7 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = i) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (IntArray.seg tmp 0 (i + 1 ) (app (tmp_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p120_maximum_safety_wit_8 := 
forall (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) ,
  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size tmp_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p120_maximum_safety_wit_9 := 
forall (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) (sorted_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation tmp_l sorted_l ) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval k )
  **  (IntArray.seg tmp 0 arr_size sorted_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_10 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
|--
  “ (((arr_size_pre - k_pre ) + i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((arr_size_pre - k_pre ) + i )) ”
.

Definition p120_maximum_safety_wit_11 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
|--
  “ ((arr_size_pre - k_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (arr_size_pre - k_pre )) ”
.

Definition p120_maximum_safety_wit_12 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i))) ((cons ((Znth ((arr_size_pre - k_pre ) + i ) sorted_full_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p120_maximum_entail_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (k_pre > 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.undef_full retval arr_size_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (tmp_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < 0)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (IntArray.seg retval 0 0 tmp_l )
  **  (IntArray.undef_seg retval 0 arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_entail_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l_2: (@list Z)) (tmp: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l_2)) = i) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Znth j tmp_l_2 0) = (Znth j input_l 0))) ”
  &&  (IntArray.seg tmp 0 (i + 1 ) (app (tmp_l_2) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (tmp_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = (i + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (IntArray.seg tmp 0 (i + 1 ) tmp_l )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_entail_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l_2: (@list Z)) (tmp: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l_2)) = i) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 tmp_l_2 0) = (Znth j_2 input_l 0))) ”
  &&  (IntArray.seg tmp 0 i tmp_l_2 )
  **  (IntArray.undef_seg tmp i arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (tmp_l: (@list Z))  (out: Z) ,
  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size_pre) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size_pre tmp_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_entail_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) (sorted_l_2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_size = (Zlength (sorted_l_2))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation tmp_l sorted_l_2 ) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  (IntArray.undef_full retval k )
  **  (IntArray.seg tmp 0 arr_size sorted_l_2 )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval 0 0 (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (0)) )
  **  (IntArray.undef_seg retval 0 k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
.

Definition p120_maximum_entail_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (i: Z) ,
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l_2)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l_2)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i))) ((cons ((Znth ((arr_size_pre - k_pre ) + i ) sorted_full_l_2 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (i + 1 ) (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) ((i + 1 ))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
.

Definition p120_maximum_return_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (data_2: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i >= k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data_2 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (k_pre = (Zlength (output_l))) ” 
  &&  “ (problem_120_spec input_l k_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data k_pre output_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_return_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (k_pre <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.undef_full retval_2 0 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (k_pre = (Zlength (output_l))) ” 
  &&  “ (problem_120_spec input_l k_pre output_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data k_pre output_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_2_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (k_pre <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 >= 0) ” 
  &&  “ (0 < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_2_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (k_pre <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 >= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (k_pre <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_2 := p120_maximum_partial_solve_wit_2_pure -> p120_maximum_partial_solve_wit_2_aux.

Definition p120_maximum_partial_solve_wit_3_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (k_pre > 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((( &( "tmp" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_3_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (k_pre > 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (k_pre > 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_3 := p120_maximum_partial_solve_wit_3_pure -> p120_maximum_partial_solve_wit_3_aux.

Definition p120_maximum_partial_solve_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = i) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = i) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
.

Definition p120_maximum_partial_solve_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = i) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (tmp_l)) = i) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ”
  &&  (((tmp + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i tmp_l )
.

Definition p120_maximum_partial_solve_wit_6_pure := 
forall (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) ,
  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size tmp_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size = arr_size) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_6_aux := 
forall (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) ,
  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size tmp_l )
  **  (IntArray.full arr arr_size input_l )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size = arr_size) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  (IntArray.seg tmp 0 arr_size tmp_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr arr_size input_l )
.

Definition p120_maximum_partial_solve_wit_6 := p120_maximum_partial_solve_wit_6_pure -> p120_maximum_partial_solve_wit_6_aux.

Definition p120_maximum_partial_solve_wit_7_pure := 
forall (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation tmp_l sorted_l ) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  (IntArray.seg tmp 0 arr_size sorted_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
|--
  “ (k >= 0) ” 
  &&  “ (k < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_7_aux := 
forall (input_l: (@list Z)) (tmp_l: (@list Z)) (tmp: Z) (out: Z) (i: Z) (arr_size: Z) (k: Z) (arr: Z) (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation tmp_l sorted_l ) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  (IntArray.seg tmp 0 arr_size sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr arr_size input_l )
|--
  “ (k >= 0) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation tmp_l sorted_l ) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = arr_size) ” 
  &&  “ (1 <= arr_size) ” 
  &&  “ (arr_size <= 1000) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (arr_size = (Zlength (tmp_l))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size)) -> ((Znth j tmp_l 0) = (Znth j input_l 0))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ”
  &&  (IntArray.seg tmp 0 arr_size sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr arr_size input_l )
.

Definition p120_maximum_partial_solve_wit_7 := p120_maximum_partial_solve_wit_7_pure -> p120_maximum_partial_solve_wit_7_aux.

Definition p120_maximum_partial_solve_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
|--
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (((tmp + (((arr_size_pre - k_pre ) + i ) * sizeof(INT) ) )) # Int  |-> (Znth ((arr_size_pre - k_pre ) + i ) sorted_full_l 0))
  **  (IntArray.missing_i tmp ((arr_size_pre - k_pre ) + i ) 0 arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
.

Definition p120_maximum_partial_solve_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ (i < k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
.

Definition p120_maximum_partial_solve_wit_10_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i >= k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (tmp <> 0) ”
.

Definition p120_maximum_partial_solve_wit_10_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (input_l: (@list Z)) (tmp: Z) (data: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (i: Z) ,
  “ (i >= k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (i >= k_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ ((Zlength (sorted_l)) = arr_size_pre) ” 
  &&  “ ((Zlength (sorted_full_l)) = arr_size_pre) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
.

Definition p120_maximum_partial_solve_wit_10 := p120_maximum_partial_solve_wit_10_pure -> p120_maximum_partial_solve_wit_10_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p120_maximum_safety_wit_1 : p120_maximum_safety_wit_1.
Axiom proof_of_p120_maximum_safety_wit_2 : p120_maximum_safety_wit_2.
Axiom proof_of_p120_maximum_safety_wit_3 : p120_maximum_safety_wit_3.
Axiom proof_of_p120_maximum_safety_wit_4 : p120_maximum_safety_wit_4.
Axiom proof_of_p120_maximum_safety_wit_5 : p120_maximum_safety_wit_5.
Axiom proof_of_p120_maximum_safety_wit_6 : p120_maximum_safety_wit_6.
Axiom proof_of_p120_maximum_safety_wit_7 : p120_maximum_safety_wit_7.
Axiom proof_of_p120_maximum_safety_wit_8 : p120_maximum_safety_wit_8.
Axiom proof_of_p120_maximum_safety_wit_9 : p120_maximum_safety_wit_9.
Axiom proof_of_p120_maximum_safety_wit_10 : p120_maximum_safety_wit_10.
Axiom proof_of_p120_maximum_safety_wit_11 : p120_maximum_safety_wit_11.
Axiom proof_of_p120_maximum_safety_wit_12 : p120_maximum_safety_wit_12.
Axiom proof_of_p120_maximum_entail_wit_1 : p120_maximum_entail_wit_1.
Axiom proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Axiom proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Axiom proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Axiom proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Axiom proof_of_p120_maximum_return_wit_1 : p120_maximum_return_wit_1.
Axiom proof_of_p120_maximum_return_wit_2 : p120_maximum_return_wit_2.
Axiom proof_of_p120_maximum_partial_solve_wit_1 : p120_maximum_partial_solve_wit_1.
Axiom proof_of_p120_maximum_partial_solve_wit_2_pure : p120_maximum_partial_solve_wit_2_pure.
Axiom proof_of_p120_maximum_partial_solve_wit_2 : p120_maximum_partial_solve_wit_2.
Axiom proof_of_p120_maximum_partial_solve_wit_3_pure : p120_maximum_partial_solve_wit_3_pure.
Axiom proof_of_p120_maximum_partial_solve_wit_3 : p120_maximum_partial_solve_wit_3.
Axiom proof_of_p120_maximum_partial_solve_wit_4 : p120_maximum_partial_solve_wit_4.
Axiom proof_of_p120_maximum_partial_solve_wit_5 : p120_maximum_partial_solve_wit_5.
Axiom proof_of_p120_maximum_partial_solve_wit_6_pure : p120_maximum_partial_solve_wit_6_pure.
Axiom proof_of_p120_maximum_partial_solve_wit_6 : p120_maximum_partial_solve_wit_6.
Axiom proof_of_p120_maximum_partial_solve_wit_7_pure : p120_maximum_partial_solve_wit_7_pure.
Axiom proof_of_p120_maximum_partial_solve_wit_7 : p120_maximum_partial_solve_wit_7.
Axiom proof_of_p120_maximum_partial_solve_wit_8 : p120_maximum_partial_solve_wit_8.
Axiom proof_of_p120_maximum_partial_solve_wit_9 : p120_maximum_partial_solve_wit_9.
Axiom proof_of_p120_maximum_partial_solve_wit_10_pure : p120_maximum_partial_solve_wit_10_pure.
Axiom proof_of_p120_maximum_partial_solve_wit_10 : p120_maximum_partial_solve_wit_10.

End VC_Correct.
