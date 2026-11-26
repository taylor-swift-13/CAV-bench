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
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function all_prefixes -----*)

Definition all_prefixes_safety_wit_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (problem_14_pre_z str_l )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 retval )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition all_prefixes_safety_wit_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (problem_14_pre_z str_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 retval )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition all_prefixes_safety_wit_3 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
).

Definition all_prefixes_safety_wit_3_split_goal_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) <= INT_MAX) ”
.

Definition all_prefixes_safety_wit_3_split_goal_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition all_prefixes_safety_wit_4 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition all_prefixes_safety_wit_5 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (i = 0)) (PreH10 : (cur_v = 0)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition all_prefixes_safety_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (i = 0)) (PreH10 : (cur_v = 0)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition all_prefixes_safety_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_8 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_9 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_10 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_11 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition all_prefixes_safety_wit_12 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l (i + 1 ) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )) (PreH7 : ((Zlength ((app (output_ptrs) ((cons (cur_v) ((@nil Z))))))) = (i + 1 ))) (PreH8 : (0 < (i + 1 ))) (PreH9 : (cur_v = (Znth (i) ((app (output_ptrs) ((cons (cur_v) ((@nil Z)))))) (0)))) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 (i + 1 ) (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (prefix_rows_heap_14 (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_entail_wit_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (problem_14_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 retval )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l 0 output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (0 < 0) ” 
  &&  “ (0 = (Znth ((0 - 1 )) (output_ptrs) (0))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 retval )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l 0 output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 retval )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
.

Definition all_prefixes_entail_wit_2_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n_v)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_v)) (PreH6 : (n_v = (string_length (str_l)))) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : (problem_14_pre_z str_l )) (PreH9 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH10 : ((Zlength (output_ptrs_2)) = i)) (PreH11 : (i = 0)) (PreH12 : (cur_v = 0)) (PreH13 : (out_v <> 0)) (PreH14 : (data_v <> 0)) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n_v)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_v)) (PreH6 : (n_v = (string_length (str_l)))) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : (problem_14_pre_z str_l )) (PreH9 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH10 : ((Zlength (output_ptrs_2)) = i)) (PreH11 : (i = 0)) (PreH12 : (cur_v = 0)) (PreH13 : (out_v <> 0)) (PreH14 : (data_v <> 0)) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
).

Definition all_prefixes_entail_wit_2_2 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n_v)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_v)) (PreH6 : (n_v = (string_length (str_l)))) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : (problem_14_pre_z str_l )) (PreH9 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH10 : ((Zlength (output_ptrs_2)) = i)) (PreH11 : (0 < i)) (PreH12 : (cur_v = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH13 : (out_v <> 0)) (PreH14 : (data_v <> 0)) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n_v)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_v)) (PreH6 : (n_v = (string_length (str_l)))) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : (problem_14_pre_z str_l )) (PreH9 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH10 : ((Zlength (output_ptrs_2)) = i)) (PreH11 : (0 < i)) (PreH12 : (cur_v = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH13 : (out_v <> 0)) (PreH14 : (data_v <> 0)) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (retval <> 0) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
).

Definition all_prefixes_entail_wit_3 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (retval: Z) (PreH1 : (retval = cur_v)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n_v)) (PreH5 : (n_v = (string_length (str_l)))) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH9 : ((Zlength (output_ptrs_2)) = i)) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (cur_v <> 0)) ,
  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (retval: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (retval = cur_v)) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < n_v)) (PreH6 : (n_v = (string_length (str_l)))) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : (problem_14_pre_z str_l )) (PreH9 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH10 : ((Zlength (output_ptrs_2)) = i)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) (PreH13 : (cur_v <> 0)) ,
  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
).

Definition all_prefixes_entail_wit_4 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n_v)) (PreH5 : (n_v = (string_length (str_l)))) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH9 : ((Zlength (output_ptrs_2)) = i)) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (cur_v <> 0)) ,
  (CharArray.full cur_v ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg cur_v ((i + 1 ) + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 2 ) (prefix_row_14 (str_l) (i)) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= (i + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < n_v)) (PreH6 : (n_v = (string_length (str_l)))) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : (problem_14_pre_z str_l )) (PreH9 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH10 : ((Zlength (output_ptrs_2)) = i)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) (PreH13 : (cur_v <> 0)) ,
  (CharArray.full cur_v ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.full cur_v (i + 2 ) (prefix_row_14 (str_l) (i)) )
).

Definition all_prefixes_entail_wit_5 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (i + 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n_v)) (PreH5 : (n_v = (string_length (str_l)))) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH9 : ((Zlength (output_ptrs_2)) = i)) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (cur_v <> 0)) ,
  (PtrArray.seg data_v 0 (i + 1 ) (app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.full cur_v (i + 2 ) (prefix_row_14 (str_l) (i)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) ) ” 
  &&  “ ((Zlength ((app (output_ptrs) ((cons (cur_v) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (cur_v = (Znth (i) ((app (output_ptrs) ((cons (cur_v) ((@nil Z)))))) (0))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 (i + 1 ) (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (prefix_rows_heap_14 (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (i + 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n_v)) (PreH5 : (n_v = (string_length (str_l)))) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH9 : ((Zlength (output_ptrs_2)) = i)) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (cur_v <> 0)) ,
  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.full cur_v (i + 2 ) (prefix_row_14 (str_l) (i)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))) = (app (output_ptrs) ((cons (cur_v) ((@nil Z)))))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) ) ” 
  &&  “ ((Zlength ((app (output_ptrs) ((cons (cur_v) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (cur_v = (Znth (i) ((app (output_ptrs) ((cons (cur_v) ((@nil Z)))))) (0))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (prefix_rows_heap_14 (app (output_ptrs) ((cons (cur_v) ((@nil Z))))) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )
).

Definition all_prefixes_entail_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l (i + 1 ) (app (output_rows_2) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )) (PreH7 : ((Zlength ((app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))))) = (i + 1 ))) (PreH8 : (0 < (i + 1 ))) (PreH9 : (cur_v = (Znth (i) ((app (output_ptrs_2) ((cons (cur_v) ((@nil Z)))))) (0)))) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (cur_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 (i + 1 ) (app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (prefix_rows_heap_14 (app (output_ptrs_2) ((cons (cur_v) ((@nil Z))))) (app (output_rows_2) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (cur_v = (Znth (((i + 1 ) - 1 )) (output_ptrs) (0))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (cur_v = 0) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
.

Definition all_prefixes_entail_wit_7_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i >= n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH8 : ((Zlength (output_ptrs_2)) = i)) (PreH9 : (i = 0)) (PreH10 : (cur_v = 0)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l n_v output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = n_v) ” 
  &&  “ (n_v = 0) ” 
  &&  “ (cur_v = 0) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 n_v output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l n_v output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = n_v) ” 
  &&  “ (0 < n_v) ” 
  &&  “ (cur_v = (Znth ((n_v - 1 )) (output_ptrs) (0))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 n_v output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
.

Definition all_prefixes_entail_wit_7_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i >= n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH8 : ((Zlength (output_ptrs_2)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l n_v output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = n_v) ” 
  &&  “ (n_v = 0) ” 
  &&  “ (cur_v = 0) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 n_v output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l n_v output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = n_v) ” 
  &&  “ (0 < n_v) ” 
  &&  “ (cur_v = (Znth ((n_v - 1 )) (output_ptrs) (0))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 n_v output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
.

Definition all_prefixes_return_wit_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (PreH1 : (0 <= n_v)) (PreH2 : (n_v = (string_length (str_l)))) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (prefix_rows_state_14 str_l n_v output_rows_2 )) (PreH6 : ((Zlength (output_ptrs_2)) = n_v)) (PreH7 : (n_v = 0)) (PreH8 : (cur_v = 0)) (PreH9 : (out_v <> 0)) (PreH10 : (data_v <> 0)) (PreH11 : (problem_14_spec_z str_l output_rows_2 )) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 n_v output_ptrs_2 )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out_v <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = (string_length (str_l))) ” 
  &&  “ ((Zlength (output_ptrs)) = (string_length (str_l))) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (string_length (str_l)))
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (string_length (str_l)) output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l n_v output_rows_2 )) (PreH7 : ((Zlength (output_ptrs_2)) = n_v)) (PreH8 : (n_v = 0)) (PreH9 : (cur_v = 0)) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (problem_14_spec_z str_l output_rows_2 )) ,
  (PtrArray.seg data_v 0 n_v output_ptrs_2 )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n_v = (string_length (str_l))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ ((Zlength (output_rows)) = (string_length (str_l))) ” 
  &&  “ ((Zlength (output_ptrs)) = (string_length (str_l))) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (PtrArray.seg data_v 0 (string_length (str_l)) output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
).

Definition all_prefixes_return_wit_2 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (PreH1 : (0 <= n_v)) (PreH2 : (n_v = (string_length (str_l)))) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (prefix_rows_state_14 str_l n_v output_rows_2 )) (PreH6 : ((Zlength (output_ptrs_2)) = n_v)) (PreH7 : (0 < n_v)) (PreH8 : (cur_v = (Znth ((n_v - 1 )) (output_ptrs_2) (0)))) (PreH9 : (out_v <> 0)) (PreH10 : (data_v <> 0)) (PreH11 : (problem_14_spec_z str_l output_rows_2 )) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 n_v output_ptrs_2 )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out_v <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = (string_length (str_l))) ” 
  &&  “ ((Zlength (output_ptrs)) = (string_length (str_l))) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (string_length (str_l)))
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (string_length (str_l)) output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l n_v output_rows_2 )) (PreH7 : ((Zlength (output_ptrs_2)) = n_v)) (PreH8 : (0 < n_v)) (PreH9 : (cur_v = (Znth ((n_v - 1 )) (output_ptrs_2) (0)))) (PreH10 : (out_v <> 0)) (PreH11 : (data_v <> 0)) (PreH12 : (problem_14_spec_z str_l output_rows_2 )) ,
  (PtrArray.seg data_v 0 n_v output_ptrs_2 )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n_v = (string_length (str_l))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ ((Zlength (output_rows)) = (string_length (str_l))) ” 
  &&  “ ((Zlength (output_ptrs)) = (string_length (str_l))) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (PtrArray.seg data_v 0 (string_length (str_l)) output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
).

Definition all_prefixes_partial_solve_wit_1_pure := 
forall (str_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_1_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) ,
  (store_string str_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ”
  &&  (store_string str_pre str_l )
.

Definition all_prefixes_partial_solve_wit_1 := all_prefixes_partial_solve_wit_1_pure -> all_prefixes_partial_solve_wit_1_aux.

Definition all_prefixes_partial_solve_wit_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str_l)))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (problem_14_pre_z str_l )) ,
  (store_string str_pre str_l )
|--
  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition all_prefixes_partial_solve_wit_3_pure := 
(
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ”
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : ((string_length (str_l)) <= 100)) (PreH9 : (problem_14_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= retval) ”
).

Definition all_prefixes_partial_solve_wit_3_pure_split_goal_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (str_l)))) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (valid_string str_l )) (PreH7 : (valid_prefixes_14 str_l )) (PreH8 : ((string_length (str_l)) <= 100)) (PreH9 : (problem_14_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= retval) ”
.

Definition all_prefixes_partial_solve_wit_3_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition all_prefixes_partial_solve_wit_3 := all_prefixes_partial_solve_wit_3_pure -> all_prefixes_partial_solve_wit_3_aux.

Definition all_prefixes_partial_solve_wit_4_pure := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ”
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (i < n_v)) (PreH7 : (0 <= i)) (PreH8 : (i <= n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (0 < i)) (PreH15 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH16 : (out_v <> 0)) (PreH17 : (data_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) < INT_MAX) ”
).

Definition all_prefixes_partial_solve_wit_4_pure_split_goal_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (i < n_v)) (PreH7 : (0 <= i)) (PreH8 : (i <= n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (0 < i)) (PreH15 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH16 : (out_v <> 0)) (PreH17 : (data_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_4_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (0 < i)) (PreH10 : (cur_v = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n_v) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (0 < i) ” 
  &&  “ (cur_v = (Znth ((i - 1 )) (output_ptrs) (0))) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
.

Definition all_prefixes_partial_solve_wit_4 := all_prefixes_partial_solve_wit_4_pure -> all_prefixes_partial_solve_wit_4_aux.

Definition all_prefixes_partial_solve_wit_5_pure := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (i = 0)) (PreH10 : (cur_v = 0)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_5_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (cur_v: Z) (n_v: Z) (data_v: Z) (out_v: Z) (PreH1 : (i < n_v)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_v)) (PreH4 : (n_v = (string_length (str_l)))) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (prefix_rows_state_14 str_l i output_rows )) (PreH8 : ((Zlength (output_ptrs)) = i)) (PreH9 : (i = 0)) (PreH10 : (cur_v = 0)) (PreH11 : (out_v <> 0)) (PreH12 : (data_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n_v) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (i = 0) ” 
  &&  “ (cur_v = 0) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
.

Definition all_prefixes_partial_solve_wit_5 := all_prefixes_partial_solve_wit_5_pure -> all_prefixes_partial_solve_wit_5_aux.

Definition all_prefixes_partial_solve_wit_6_pure := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (((Zlength (output_ptrs)) + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))))) = ((Zlength (output_ptrs)) + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))) ) ”
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))))) = ((Zlength (output_ptrs)) + 1 )) ” 
  &&  “ (((Zlength (output_ptrs)) + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
).

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))) ) ”
.

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))))) = ((Zlength (output_ptrs)) + 1 )) ”
.

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_3 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (((Zlength (output_ptrs)) + 1 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_4 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ ((i + 1 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_5 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ”
.

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n_v <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n_v >= INT_MIN)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < n_v)) (PreH9 : (n_v = (string_length (str_l)))) (PreH10 : (valid_prefixes_14 str_l )) (PreH11 : (problem_14_pre_z str_l )) (PreH12 : (prefix_rows_state_14 str_l i output_rows )) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (out_v <> 0)) (PreH15 : (data_v <> 0)) (PreH16 : (cur_v <> 0)) ,
  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "data" ) )) # Ptr  |-> data_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
.

Definition all_prefixes_partial_solve_wit_6_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (((Zlength (output_ptrs)) + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))))) = ((Zlength (output_ptrs)) + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (output_ptrs)))) ) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (CharArray.undef_full cur_v (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
.

Definition all_prefixes_partial_solve_wit_6 := all_prefixes_partial_solve_wit_6_pure -> all_prefixes_partial_solve_wit_6_aux.

Definition all_prefixes_partial_solve_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur_v (i + 1 ) (i + 2 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (((cur_v + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i cur_v (i + 1 ) (i + 1 ) (i + 2 ) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
.

Definition all_prefixes_partial_solve_wit_8 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out_v: Z) (data_v: Z) (n_v: Z) (cur_v: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_v)) (PreH3 : (n_v = (string_length (str_l)))) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (prefix_rows_state_14 str_l i output_rows )) (PreH7 : ((Zlength (output_ptrs)) = i)) (PreH8 : (out_v <> 0)) (PreH9 : (data_v <> 0)) (PreH10 : (cur_v <> 0)) ,
  (store_string str_pre str_l )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (PtrArray.undef_seg data_v i n_v )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 2 ) (prefix_row_14 (str_l) (i)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (i + 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_v) ” 
  &&  “ (n_v = (string_length (str_l))) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (out_v <> 0) ” 
  &&  “ (data_v <> 0) ” 
  &&  “ (cur_v <> 0) ”
  &&  (((data_v + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data_v (i + 1 ) n_v )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v)
  **  ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_v)
  **  (PtrArray.seg data_v 0 i output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur_v (i + 2 ) (prefix_row_14 (str_l) (i)) )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_all_prefixes_safety_wit_1 : all_prefixes_safety_wit_1.
Axiom proof_of_all_prefixes_safety_wit_2 : all_prefixes_safety_wit_2.
Axiom proof_of_all_prefixes_safety_wit_3 : all_prefixes_safety_wit_3.
Axiom proof_of_all_prefixes_safety_wit_4 : all_prefixes_safety_wit_4.
Axiom proof_of_all_prefixes_safety_wit_5 : all_prefixes_safety_wit_5.
Axiom proof_of_all_prefixes_safety_wit_6 : all_prefixes_safety_wit_6.
Axiom proof_of_all_prefixes_safety_wit_7 : all_prefixes_safety_wit_7.
Axiom proof_of_all_prefixes_safety_wit_8 : all_prefixes_safety_wit_8.
Axiom proof_of_all_prefixes_safety_wit_9 : all_prefixes_safety_wit_9.
Axiom proof_of_all_prefixes_safety_wit_10 : all_prefixes_safety_wit_10.
Axiom proof_of_all_prefixes_safety_wit_11 : all_prefixes_safety_wit_11.
Axiom proof_of_all_prefixes_safety_wit_12 : all_prefixes_safety_wit_12.
Axiom proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Axiom proof_of_all_prefixes_entail_wit_2_1 : all_prefixes_entail_wit_2_1.
Axiom proof_of_all_prefixes_entail_wit_2_2 : all_prefixes_entail_wit_2_2.
Axiom proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Axiom proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Axiom proof_of_all_prefixes_entail_wit_5 : all_prefixes_entail_wit_5.
Axiom proof_of_all_prefixes_entail_wit_6 : all_prefixes_entail_wit_6.
Axiom proof_of_all_prefixes_entail_wit_7_1 : all_prefixes_entail_wit_7_1.
Axiom proof_of_all_prefixes_entail_wit_7_2 : all_prefixes_entail_wit_7_2.
Axiom proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Axiom proof_of_all_prefixes_return_wit_2 : all_prefixes_return_wit_2.
Axiom proof_of_all_prefixes_partial_solve_wit_1_pure : all_prefixes_partial_solve_wit_1_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_1 : all_prefixes_partial_solve_wit_1.
Axiom proof_of_all_prefixes_partial_solve_wit_2 : all_prefixes_partial_solve_wit_2.
Axiom proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_3 : all_prefixes_partial_solve_wit_3.
Axiom proof_of_all_prefixes_partial_solve_wit_4_pure : all_prefixes_partial_solve_wit_4_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_4 : all_prefixes_partial_solve_wit_4.
Axiom proof_of_all_prefixes_partial_solve_wit_5_pure : all_prefixes_partial_solve_wit_5_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_5 : all_prefixes_partial_solve_wit_5.
Axiom proof_of_all_prefixes_partial_solve_wit_6_pure : all_prefixes_partial_solve_wit_6_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_6 : all_prefixes_partial_solve_wit_6.
Axiom proof_of_all_prefixes_partial_solve_wit_7 : all_prefixes_partial_solve_wit_7.
Axiom proof_of_all_prefixes_partial_solve_wit_8 : all_prefixes_partial_solve_wit_8.

End VC_Correct.
