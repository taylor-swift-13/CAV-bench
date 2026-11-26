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
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (data: Z) (out: Z) (cur_v: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition all_prefixes_safety_wit_4 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (data: Z) (out: Z) (cur_v: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition all_prefixes_safety_wit_5 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : (problem_14_pre_z str_l )) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (prefix_rows_state_14 str_l i output_rows )) (PreH14 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH15 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH16 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH17 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : (problem_14_pre_z str_l )) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (prefix_rows_state_14 str_l i output_rows )) (PreH14 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH15 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH16 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH17 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (retval = cur)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) (PreH15 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH16 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH17 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_8 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (retval = cur)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) (PreH15 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH16 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH17 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_9 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (retval = cur)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) (PreH15 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH16 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH17 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition all_prefixes_safety_wit_10 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows_next: (@list (@list Z))) (output_ptrs_next: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : (problem_14_pre_z str_l )) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= (i + 1 ))) (PreH10 : ((i + 1 ) <= n)) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (output_rows_next = (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))))) (PreH14 : (output_ptrs_next = (app (output_ptrs) ((cons (cur) ((@nil Z))))))) (PreH15 : ((prefix_row_14 (str_l) (i)) = (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))))) (PreH16 : ((Zlength (output_rows_next)) = (i + 1 ))) (PreH17 : ((Zlength (output_ptrs_next)) = (i + 1 ))) (PreH18 : (prefix_rows_state_14 str_l (i + 1 ) output_rows_next )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs_next )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs_next output_rows_next )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_entail_wit_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (problem_14_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 retval )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (prefix_rows_state_14 str_l 0 output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 retval )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (problem_14_pre_z str_l )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (prefix_rows_state_14 str_l 0 output_rows ) ”
  &&  (prefix_rows_heap_14 (@nil Z) output_rows )
).

Definition all_prefixes_entail_wit_2 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((Zlength (output_rows_2)) = i)) (PreH15 : ((Zlength (output_ptrs_2)) = i)) (PreH16 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (source_tail: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l))))) ” 
  &&  “ (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l))))) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((Zlength (output_rows_2)) = i)) (PreH15 : ((Zlength (output_ptrs_2)) = i)) (PreH16 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l))))) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
).

Definition all_prefixes_entail_wit_3 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (retval = cur)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((Zlength (output_rows_2)) = i)) (PreH15 : ((Zlength (output_ptrs_2)) = i)) (PreH16 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH17 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH18 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH19 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH20 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs_2) ((cons (cur) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (CharArray.full cur ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs_next: (@list Z))  (output_rows_next: (@list (@list Z)))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (output_rows_next = (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z))))))) ” 
  &&  “ (output_ptrs_next = (app (output_ptrs) ((cons (cur) ((@nil Z)))))) ” 
  &&  “ ((prefix_row_14 (str_l) (i)) = (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ ((Zlength (output_rows_next)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs_next)) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows_next ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs_next )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs_next output_rows_next )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (retval = cur)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((Zlength (output_rows_2)) = i)) (PreH15 : ((Zlength (output_ptrs_2)) = i)) (PreH16 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH17 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH18 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH19 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH20 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app (output_ptrs_2) ((cons (cur) ((@nil Z))))) = (app (output_ptrs) ((cons (cur) ((@nil Z)))))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((prefix_row_14 (str_l) (i)) = (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))))) = (i + 1 )) ” 
  &&  “ ((Zlength ((app (output_ptrs) ((cons (cur) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) ) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (prefix_rows_heap_14 (app (output_ptrs) ((cons (cur) ((@nil Z))))) (app (output_rows) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))) )
).

Definition all_prefixes_entail_wit_4 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_next: (@list (@list Z))) (output_ptrs_next: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : (problem_14_pre_z str_l )) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= (i + 1 ))) (PreH10 : ((i + 1 ) <= n)) (PreH11 : ((Zlength (output_rows_2)) = i)) (PreH12 : ((Zlength (output_ptrs_2)) = i)) (PreH13 : (output_rows_next = (app (output_rows_2) ((cons ((prefix_row_14 (str_l) (i))) ((@nil (@list Z)))))))) (PreH14 : (output_ptrs_next = (app (output_ptrs_2) ((cons (cur) ((@nil Z))))))) (PreH15 : ((prefix_row_14 (str_l) (i)) = (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))))) (PreH16 : ((Zlength (output_rows_next)) = (i + 1 ))) (PreH17 : ((Zlength (output_ptrs_next)) = (i + 1 ))) (PreH18 : (prefix_rows_state_14 str_l (i + 1 ) output_rows_next )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs_next )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs_next output_rows_next )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
.

Definition all_prefixes_return_wit_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (data_2: Z) (out: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data_2 <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((Zlength (output_rows_2)) = i)) (PreH13 : ((Zlength (output_ptrs_2)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 i n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = (string_length (str_l))) ” 
  &&  “ ((Zlength (output_ptrs)) = (string_length (str_l))) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (string_length (str_l)))
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (string_length (str_l)) output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (i: Z) (data_2: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((Zlength (output_rows_2)) = i)) (PreH14 : ((Zlength (output_ptrs_2)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_rows)) = (string_length (str_l))) ” 
  &&  “ ((Zlength (output_ptrs)) = (string_length (str_l))) ” 
  &&  “ (problem_14_spec_z str_l output_rows ) ”
  &&  (PtrArray.seg data_2 0 (string_length (str_l)) output_ptrs )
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
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (data: Z) (out: Z) (cur_v: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_4_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
.

Definition all_prefixes_partial_solve_wit_4 := all_prefixes_partial_solve_wit_4_pure -> all_prefixes_partial_solve_wit_4_aux.

Definition all_prefixes_partial_solve_wit_5_pure := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : (problem_14_pre_z str_l )) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (prefix_rows_state_14 str_l i output_rows )) (PreH14 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH15 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH16 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH17 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_5_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : (problem_14_pre_z str_l )) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (prefix_rows_state_14 str_l i output_rows )) (PreH14 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH15 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH16 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH17 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l))))) ” 
  &&  “ (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l))))) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
.

Definition all_prefixes_partial_solve_wit_5 := all_prefixes_partial_solve_wit_5_pure -> all_prefixes_partial_solve_wit_5_aux.

Definition all_prefixes_partial_solve_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (retval = cur)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Zlength (output_rows)) = i)) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (prefix_rows_state_14 str_l i output_rows )) (PreH15 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH16 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH17 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ (retval = cur) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l))))) ” 
  &&  “ (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l))))) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (((cur + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i cur (i + 1 ) (i + 1 ) (i + 2 ) )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
.

Definition all_prefixes_partial_solve_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (source_tail: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (retval = cur)) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l)))))) (PreH17 : (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))))) (PreH18 : ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 ))) (PreH19 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg cur ((i + 1 ) + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
|--
  “ (0 <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (retval = cur) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((prefix_row_payload_14 (str_l) (i)) = (sublist (0) ((i + 1 )) ((c_string (str_l))))) ” 
  &&  “ (source_tail = (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l))))) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (CharArray.full cur ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) source_tail )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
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
Axiom proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Axiom proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Axiom proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Axiom proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Axiom proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Axiom proof_of_all_prefixes_partial_solve_wit_1_pure : all_prefixes_partial_solve_wit_1_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_1 : all_prefixes_partial_solve_wit_1.
Axiom proof_of_all_prefixes_partial_solve_wit_2 : all_prefixes_partial_solve_wit_2.
Axiom proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_3 : all_prefixes_partial_solve_wit_3.
Axiom proof_of_all_prefixes_partial_solve_wit_4_pure : all_prefixes_partial_solve_wit_4_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_4 : all_prefixes_partial_solve_wit_4.
Axiom proof_of_all_prefixes_partial_solve_wit_5_pure : all_prefixes_partial_solve_wit_5_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_5 : all_prefixes_partial_solve_wit_5.
Axiom proof_of_all_prefixes_partial_solve_wit_6 : all_prefixes_partial_solve_wit_6.
Axiom proof_of_all_prefixes_partial_solve_wit_7 : all_prefixes_partial_solve_wit_7.

End VC_Correct.
