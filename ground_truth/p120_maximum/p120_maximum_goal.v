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
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (arr_pre <> 0)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre <= 1000)) (PreH5 : (0 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (arr_pre <> 0)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre <= 1000)) (PreH5 : (0 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (arr_pre <> 0)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre <= 1000)) (PreH5 : (0 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (k_pre <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 0 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_6 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre > 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 arr_size_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_7 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l)))) (PreH14 : (tmp_l = (copy_prefix (input_l) (i)))) ,
  (IntArray.seg tmp 0 (i + 1 ) (app (tmp_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p120_maximum_safety_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 < k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> arr_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p120_maximum_safety_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval k_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> arr_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p120_maximum_safety_wit_10 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : (Permutation input_l sorted_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ (((arr_size_pre - k_pre ) + i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((arr_size_pre - k_pre ) + i )) ”
.

Definition p120_maximum_safety_wit_11 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : (Permutation input_l sorted_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ ((arr_size_pre - k_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (arr_size_pre - k_pre )) ”
.

Definition p120_maximum_safety_wit_12 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : (Permutation input_l sorted_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)))) ,
  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth ((arr_size_pre - k_pre ) + i ) sorted_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p120_maximum_entail_wit_1 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre > 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (tmp_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (0 = (Zlength (tmp_l))) ” 
  &&  “ (tmp_l = (copy_prefix (input_l) (0))) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 tmp_l )
  **  (IntArray.undef_seg retval_2 0 arr_size_pre )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre > 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  TT && emp 
|--
  “ ((@nil Z) = (copy_prefix (input_l) (0))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p120_maximum_entail_wit_1_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre > 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  ((@nil Z) = (copy_prefix (input_l) (0)))
.

Definition p120_maximum_entail_wit_1_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre > 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p120_maximum_entail_wit_2 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l_2: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l_2)))) (PreH14 : (tmp_l_2 = (copy_prefix (input_l) (i)))) ,
  (IntArray.seg tmp 0 (i + 1 ) (app (tmp_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (tmp_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength (tmp_l))) ” 
  &&  “ (tmp_l = (copy_prefix (input_l) ((i + 1 )))) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 (i + 1 ) tmp_l )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l_2: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l_2)))) (PreH14 : (tmp_l_2 = (copy_prefix (input_l) (i)))) ,
  TT && emp 
|--
  “ ((i + 1 ) = (Zlength ((copy_prefix (input_l) ((i + 1 )))))) ” 
  &&  “ ((app (tmp_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix (input_l) ((i + 1 )))) ”
  &&  emp
).

Definition p120_maximum_entail_wit_2_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l_2: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l_2)))) (PreH14 : (tmp_l_2 = (copy_prefix (input_l) (i)))) ,
  ((i + 1 ) = (Zlength ((copy_prefix (input_l) ((i + 1 ))))))
.

Definition p120_maximum_entail_wit_2_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l_2: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l_2)))) (PreH14 : (tmp_l_2 = (copy_prefix (input_l) (i)))) ,
  ((app (tmp_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix (input_l) ((i + 1 ))))
.

Definition p120_maximum_entail_wit_3 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i >= arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l)))) (PreH14 : (tmp_l = (copy_prefix (input_l) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> arr_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i >= arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l)))) (PreH14 : (tmp_l = (copy_prefix (input_l) (i)))) ,
  (IntArray.seg tmp 0 i tmp_l )
|--
  (IntArray.seg tmp 0 arr_size_pre input_l )
).

Definition p120_maximum_entail_wit_3_split_goal_spatial := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i >= arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l)))) (PreH14 : (tmp_l = (copy_prefix (input_l) (i)))) ,
  (IntArray.seg tmp 0 i tmp_l )
|--
  (IntArray.seg tmp 0 arr_size_pre input_l )
.

Definition p120_maximum_entail_wit_4 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (arr_pre <> 0)) (PreH13 : (1 <= arr_size_pre)) (PreH14 : (arr_size_pre <= 1000)) (PreH15 : (0 < k_pre)) (PreH16 : (k_pre <= arr_size_pre)) (PreH17 : (arr_size_pre = (Zlength (input_l)))) (PreH18 : (problem_120_pre input_l k_pre )) ,
  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (arr_pre <> 0)) (PreH13 : (1 <= arr_size_pre)) (PreH14 : (arr_size_pre <= 1000)) (PreH15 : (0 < k_pre)) (PreH16 : (k_pre <= arr_size_pre)) (PreH17 : (arr_size_pre = (Zlength (input_l)))) (PreH18 : (problem_120_pre input_l k_pre )) ,
  TT && emp 
|--
  “ (Permutation input_l sorted_full_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_full_l ) ”
  &&  emp
).

Definition p120_maximum_entail_wit_4_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (arr_pre <> 0)) (PreH13 : (1 <= arr_size_pre)) (PreH14 : (arr_size_pre <= 1000)) (PreH15 : (0 < k_pre)) (PreH16 : (k_pre <= arr_size_pre)) (PreH17 : (arr_size_pre = (Zlength (input_l)))) (PreH18 : (problem_120_pre input_l k_pre )) ,
  (Permutation input_l sorted_full_l )
.

Definition p120_maximum_entail_wit_4_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (arr_pre <> 0)) (PreH13 : (1 <= arr_size_pre)) (PreH14 : (arr_size_pre <= 1000)) (PreH15 : (0 < k_pre)) (PreH16 : (k_pre <= arr_size_pre)) (PreH17 : (arr_size_pre = (Zlength (input_l)))) (PreH18 : (problem_120_pre input_l k_pre )) ,
  (sorted_int_list_by 1 sorted_full_l )
.

Definition p120_maximum_entail_wit_5 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (tmp: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) ,
  (IntArray.undef_full retval k_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
|--
  EX (output_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (0))) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.seg retval 0 0 output_l )
  **  (IntArray.undef_seg retval 0 k_pre )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (tmp: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) ,
  TT && emp 
|--
  “ ((@nil Z) = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (0))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p120_maximum_entail_wit_5_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (tmp: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) ,
  ((@nil Z) = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (0)))
.

Definition p120_maximum_entail_wit_5_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (tmp: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : (Permutation input_l sorted_l_2 )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p120_maximum_entail_wit_6 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  (IntArray.seg data 0 (i + 1 ) (app (output_l_2) ((cons ((Znth ((arr_size_pre - k_pre ) + i ) sorted_l_2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k_pre) ” 
  &&  “ ((i + 1 ) = (Zlength (output_l))) ” 
  &&  “ (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) ((i + 1 )))) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  TT && emp 
|--
  “ ((i + 1 ) = (Zlength ((maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) ((i + 1 )))))) ” 
  &&  “ ((app (output_l_2) ((cons ((Znth ((arr_size_pre - k_pre ) + i ) sorted_l_2 0)) ((@nil Z))))) = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) ((i + 1 )))) ”
  &&  emp
).

Definition p120_maximum_entail_wit_6_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  ((i + 1 ) = (Zlength ((maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) ((i + 1 ))))))
.

Definition p120_maximum_entail_wit_6_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  ((app (output_l_2) ((cons ((Znth ((arr_size_pre - k_pre ) + i ) sorted_l_2 0)) ((@nil Z))))) = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) ((i + 1 ))))
.

Definition p120_maximum_entail_wit_7 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i >= k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (IntArray.seg data 0 i output_l_2 )
  **  (IntArray.undef_seg data i k_pre )
|--
  EX (output_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (k_pre = (Zlength (output_l))) ” 
  &&  “ (problem_120_spec input_l k_pre output_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> k_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full data k_pre output_l )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i >= k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  TT && emp 
|--
  “ (problem_120_spec input_l k_pre output_l_2 ) ”
  &&  emp
).

Definition p120_maximum_entail_wit_7_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (sorted_l_2: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i >= k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : (Permutation input_l sorted_l_2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (maximum_output_prefix (sorted_l_2) (arr_size_pre) (k_pre) (i)))) ,
  (problem_120_spec input_l k_pre output_l_2 )
.

Definition p120_maximum_return_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (tmp: Z) (data_2: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (k_pre = (Zlength (output_l_2)))) (PreH15 : (problem_120_spec input_l k_pre output_l_2 )) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data_2 k_pre output_l_2 )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (k_pre = (Zlength (output_l))) ” 
  &&  “ (problem_120_spec input_l k_pre output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data k_pre output_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_return_wit_2 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 0 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (k_pre = (Zlength (output_l))) ” 
  &&  “ (problem_120_spec input_l k_pre output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data k_pre output_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 0 )
|--
  “ (problem_120_spec input_l k_pre (@nil Z) ) ” 
  &&  “ (k_pre = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p120_maximum_return_wit_2_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 0 )
|--
  “ (problem_120_spec input_l k_pre (@nil Z) ) ”
.

Definition p120_maximum_return_wit_2_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 0 )
|--
  “ (k_pre = (Zlength ((@nil Z)))) ”
.

Definition p120_maximum_return_wit_2_split_goal_spatial := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (k_pre <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 <= k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) ,
  (IntArray.undef_full retval_2 0 )
|--
  TT && emp 
.

Definition p120_maximum_partial_solve_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre <= 1000)) (PreH4 : (0 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_120_pre input_l k_pre )) ,
  (IntArray.full arr_pre arr_size_pre input_l )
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
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (k_pre <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 >= 0) ” 
  &&  “ (0 < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_2_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (k_pre <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_2 := p120_maximum_partial_solve_wit_2_pure -> p120_maximum_partial_solve_wit_2_aux.

Definition p120_maximum_partial_solve_wit_3_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (k_pre > 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((( &( "tmp" ) )) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_3_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (k_pre > 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p120_maximum_partial_solve_wit_3 := p120_maximum_partial_solve_wit_3_pure -> p120_maximum_partial_solve_wit_3_aux.

Definition p120_maximum_partial_solve_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l)))) (PreH14 : (tmp_l = (copy_prefix (input_l) (i)))) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (i = (Zlength (tmp_l))) ” 
  &&  “ (tmp_l = (copy_prefix (input_l) (i))) ”
  &&  (((arr_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
.

Definition p120_maximum_partial_solve_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (tmp_l: (@list Z)) (i: Z) (tmp: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (i = (Zlength (tmp_l)))) (PreH14 : (tmp_l = (copy_prefix (input_l) (i)))) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i tmp_l )
  **  (IntArray.undef_seg tmp i arr_size_pre )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (i = (Zlength (tmp_l))) ” 
  &&  “ (tmp_l = (copy_prefix (input_l) (i))) ”
  &&  (((tmp + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i tmp_l )
.

Definition p120_maximum_partial_solve_wit_6_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 < k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> arr_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_6_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (tmp: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 < k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_120_pre input_l k_pre )) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ”
  &&  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p120_maximum_partial_solve_wit_6 := p120_maximum_partial_solve_wit_6_pure -> p120_maximum_partial_solve_wit_6_aux.

Definition p120_maximum_partial_solve_wit_7_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 < k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (arr_size_pre = (Zlength (sorted_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> arr_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ”
.

Definition p120_maximum_partial_solve_wit_7_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (tmp: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre <= 1000)) (PreH6 : (0 < k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (arr_size_pre = (Zlength (sorted_l)))) (PreH10 : (problem_120_pre input_l k_pre )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation input_l sorted_l )) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
.

Definition p120_maximum_partial_solve_wit_7 := p120_maximum_partial_solve_wit_7_pure -> p120_maximum_partial_solve_wit_7_aux.

Definition p120_maximum_partial_solve_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : (Permutation input_l sorted_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)))) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ (i < k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i))) ”
  &&  (((tmp + (((arr_size_pre - k_pre ) + i ) * sizeof(INT)))) # Int  |-> (Znth ((arr_size_pre - k_pre ) + i ) sorted_l 0))
  **  (IntArray.missing_i tmp ((arr_size_pre - k_pre ) + i ) 0 arr_size_pre sorted_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i k_pre )
.

Definition p120_maximum_partial_solve_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (i: Z) (sorted_l: (@list Z)) (data: Z) (tmp: Z) (out: Z) (PreH1 : (i < k_pre)) (PreH2 : (out <> 0)) (PreH3 : (tmp <> 0)) (PreH4 : (data <> 0)) (PreH5 : (arr_pre <> 0)) (PreH6 : (1 <= arr_size_pre)) (PreH7 : (arr_size_pre <= 1000)) (PreH8 : (0 < k_pre)) (PreH9 : (k_pre <= arr_size_pre)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (arr_size_pre = (Zlength (sorted_l)))) (PreH12 : (problem_120_pre input_l k_pre )) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : (Permutation input_l sorted_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= k_pre)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i)))) ,
  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i k_pre )
|--
  “ (i < k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (output_l = (maximum_output_prefix (sorted_l) (arr_size_pre) (k_pre) (i))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) k_pre )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 i output_l )
.

Definition p120_maximum_partial_solve_wit_10_pure := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (data <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (k_pre = (Zlength (output_l)))) (PreH15 : (problem_120_spec input_l k_pre output_l )) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> k_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full data k_pre output_l )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ”
.

Definition p120_maximum_partial_solve_wit_10_aux := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_l: (@list Z)) (out: Z) (tmp: Z) (data: Z) (PreH1 : (out <> 0)) (PreH2 : (tmp <> 0)) (PreH3 : (data <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (1 <= arr_size_pre)) (PreH6 : (arr_size_pre <= 1000)) (PreH7 : (0 < k_pre)) (PreH8 : (k_pre <= arr_size_pre)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (arr_size_pre = (Zlength (sorted_l)))) (PreH11 : (problem_120_pre input_l k_pre )) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : (Permutation input_l sorted_l )) (PreH14 : (k_pre = (Zlength (output_l)))) (PreH15 : (problem_120_spec input_l k_pre output_l )) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full data k_pre output_l )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= 1000) ” 
  &&  “ (0 < k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (problem_120_pre input_l k_pre ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (k_pre = (Zlength (output_l))) ” 
  &&  “ (problem_120_spec input_l k_pre output_l ) ”
  &&  (IntArray.full tmp arr_size_pre sorted_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data k_pre output_l )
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
Axiom proof_of_p120_maximum_entail_wit_6 : p120_maximum_entail_wit_6.
Axiom proof_of_p120_maximum_entail_wit_7 : p120_maximum_entail_wit_7.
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
