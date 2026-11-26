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
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.seg tmp 0 (i + 1 ) (app ((copy_prefix (input_l) (i))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p120_maximum_safety_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre (copy_prefix (input_l) (arr_size_pre)) )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p120_maximum_safety_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (copy_prefix (input_l) (arr_size_pre)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((( &( "top" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((arr_size_pre - k_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (arr_size_pre - k_pre )) ”
.

Definition p120_maximum_safety_wit_10 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (sorted_full_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "top" ) )) # Ptr  |-> top)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 0 (sublist ((arr_size_pre - k_pre )) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 k_pre (sublist ((arr_size_pre - k_pre )) (arr_size_pre) (sorted_l)) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_11 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i))) ((cons ((Znth (i - i ) (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "top" ) )) # Ptr  |-> top)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p120_maximum_entail_wit_1 := 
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
  &&  (IntArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg retval_2 0 0 (copy_prefix (input_l) (0)) )
  **  (IntArray.undef_seg retval_2 0 arr_size_pre )
.

Definition p120_maximum_entail_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.seg tmp 0 (i + 1 ) (app ((copy_prefix (input_l) (i))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (i + 1 ) (copy_prefix (input_l) ((i + 1 ))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
.

Definition p120_maximum_entail_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i (copy_prefix (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre (copy_prefix (input_l) (arr_size_pre)) )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
.

Definition p120_maximum_entail_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (copy_prefix (input_l) (arr_size_pre)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.undef_full retval k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) ) <> 0) ” 
  &&  “ ((tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) ) = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) ) 0 0 (sublist ((arr_size_pre - k_pre )) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) ) 0 k_pre (sublist ((arr_size_pre - k_pre )) (arr_size_pre) (sorted_l)) )
  **  (IntArray.undef_full retval k_pre )
.

Definition p120_maximum_entail_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (sorted_full_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < arr_size_pre)) -> (((-1000) <= (Znth j_2 sorted_l_2 0)) /\ ((Znth j_2 sorted_l_2 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l_2)) )
  **  (IntArray.seg top 0 0 (sublist ((arr_size_pre - k_pre )) ((arr_size_pre - k_pre )) (sorted_l_2)) )
  **  (IntArray.seg top 0 k_pre (sublist ((arr_size_pre - k_pre )) (arr_size_pre) (sorted_l_2)) )
  **  (IntArray.undef_full data k_pre )
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 0 (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + 0 )) (sorted_l)) )
  **  (IntArray.seg top 0 k_pre (sublist (((arr_size_pre - k_pre ) + 0 )) (arr_size_pre) (sorted_l)) )
  **  (IntArray.seg data 0 0 (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (0)) )
  **  (IntArray.undef_seg data 0 k_pre )
.

Definition p120_maximum_entail_wit_6 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (top: Z) (data: Z) (tmp: Z) (out: Z) ,
  “ (i < k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < arr_size_pre)) -> (((-1000) <= (Znth j_2 sorted_l_2 0)) /\ ((Znth j_2 sorted_l_2 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l_2)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l_2)) )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l_2)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l)) )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
.

Definition p120_maximum_entail_wit_7 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < arr_size_pre)) -> (((-1000) <= (Znth j_2 sorted_l_2 0)) /\ ((Znth j_2 sorted_l_2 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i))) ((cons ((Znth (i - i ) (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l_2)) 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l_2)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l_2)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l_2)) )
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 (i + 1 ) (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + (i + 1 ) )) (sorted_l)) )
  **  (IntArray.seg top (i + 1 ) k_pre (sublist (((arr_size_pre - k_pre ) + (i + 1 ) )) (arr_size_pre) (sorted_l)) )
  **  (IntArray.seg data 0 (i + 1 ) (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) ((i + 1 ))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
.

Definition p120_maximum_entail_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (top: Z) (data: Z) (tmp: Z) (out: Z) ,
  “ (i >= k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < arr_size_pre)) -> (((-1000) <= (Znth j_2 sorted_l_2 0)) /\ ((Znth j_2 sorted_l_2 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l_2)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l_2)) )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l_2)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full data k_pre (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (k_pre)) )
.

Definition p120_maximum_entail_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < arr_size_pre)) -> (((-1000) <= (Znth j_2 sorted_l_2 0)) /\ ((Znth j_2 sorted_l_2 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data k_pre (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (k_pre)) )
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data k_pre (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (k_pre)) )
.

Definition p120_maximum_return_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (data_2: Z) (top: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data_2 k_pre (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (k_pre)) )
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
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i (copy_prefix (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i (copy_prefix (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
.

Definition p120_maximum_partial_solve_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i (copy_prefix (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((tmp + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i (copy_prefix (input_l) (i)) )
.

Definition p120_maximum_partial_solve_wit_6_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre (copy_prefix (input_l) (arr_size_pre)) )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength ((copy_prefix (input_l) (arr_size_pre))))) ”
.

Definition p120_maximum_partial_solve_wit_6_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre (copy_prefix (input_l) (arr_size_pre)) )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength ((copy_prefix (input_l) (arr_size_pre))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.seg tmp 0 arr_size_pre (copy_prefix (input_l) (arr_size_pre)) )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_6 := p120_maximum_partial_solve_wit_6_pure -> p120_maximum_partial_solve_wit_6_aux.

Definition p120_maximum_partial_solve_wit_7_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) ,
  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (copy_prefix (input_l) (arr_size_pre)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_7_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) ,
  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (copy_prefix (input_l) (arr_size_pre)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (copy_prefix (input_l) (arr_size_pre)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_7 := p120_maximum_partial_solve_wit_7_pure -> p120_maximum_partial_solve_wit_7_aux.

Definition p120_maximum_partial_solve_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l)) )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  (((top + (i * sizeof(INT) ) )) # Int  |-> (Znth (i - i ) (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) 0))
  **  (IntArray.missing_i top i i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
.

Definition p120_maximum_partial_solve_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < k_pre) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.seg top i k_pre (sublist (((arr_size_pre - k_pre ) + i )) (arr_size_pre) (sorted_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (arr_size_pre - k_pre ) (sublist (0) ((arr_size_pre - k_pre )) (sorted_l)) )
  **  (IntArray.seg top 0 i (sublist ((arr_size_pre - k_pre )) (((arr_size_pre - k_pre ) + i )) (sorted_l)) )
  **  (IntArray.seg data 0 i (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)) )
.

Definition p120_maximum_partial_solve_wit_10_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "top" ) )) # Ptr  |-> top)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full data k_pre (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (k_pre)) )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ”
.

Definition p120_maximum_partial_solve_wit_10_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (top: Z) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full data k_pre (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (k_pre)) )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (top <> 0) ” 
  &&  “ (top = (tmp + ((arr_size_pre - k_pre ) * sizeof(INT) ) )) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < arr_size_pre)) -> (((-1000) <= (Znth j sorted_l 0)) /\ ((Znth j sorted_l 0) <= 1000))) ”
  &&  (IntArray.full tmp arr_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data k_pre (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (k_pre)) )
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
Axiom proof_of_p120_maximum_entail_wit_1 : p120_maximum_entail_wit_1.
Axiom proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Axiom proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Axiom proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Axiom proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Axiom proof_of_p120_maximum_entail_wit_6 : p120_maximum_entail_wit_6.
Axiom proof_of_p120_maximum_entail_wit_7 : p120_maximum_entail_wit_7.
Axiom proof_of_p120_maximum_entail_wit_8 : p120_maximum_entail_wit_8.
Axiom proof_of_p120_maximum_entail_wit_9 : p120_maximum_entail_wit_9.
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
