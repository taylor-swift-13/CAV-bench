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
forall (str_pre: Z) (str_l: (@list Z)) (curv: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((Zlength (ptrs)) = i)) (PreH11 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> curv)
  **  (store_string str_pre str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition all_prefixes_safety_wit_4 := 
forall (str_pre: Z) (str_l: (@list Z)) (curv: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((Zlength (ptrs)) = i)) (PreH11 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> curv)
  **  (store_string str_pre str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition all_prefixes_safety_wit_5 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < (string_length (str_l)))) (PreH5 : (retval <> 0)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i < n)) (PreH8 : (valid_string str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (n = (string_length (str_l)))) (PreH16 : ((Zlength (ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < (string_length (str_l)))) (PreH5 : (retval <> 0)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i < n)) (PreH8 : (valid_string str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (n = (string_length (str_l)))) (PreH16 : ((Zlength (ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval_2 = retval)) (PreH4 : (0 <= i)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < (string_length (str_l)))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (i < n)) (PreH11 : (valid_string str_l )) (PreH12 : ((string_length (str_l)) <= 100)) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (n = (string_length (str_l)))) (PreH19 : ((Zlength (ptrs)) = i)) (PreH20 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_8 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval_2 = retval)) (PreH4 : (0 <= i)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < (string_length (str_l)))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (i < n)) (PreH11 : (valid_string str_l )) (PreH12 : ((string_length (str_l)) <= 100)) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (n = (string_length (str_l)))) (PreH19 : ((Zlength (ptrs)) = i)) (PreH20 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_9 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval_2 = retval)) (PreH4 : (0 <= i)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < (string_length (str_l)))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (i < n)) (PreH11 : (valid_string str_l )) (PreH12 : ((string_length (str_l)) <= 100)) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (n = (string_length (str_l)))) (PreH19 : ((Zlength (ptrs)) = i)) (PreH20 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (store_string str_pre str_l )
  **  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition all_prefixes_safety_wit_10 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) (PreH4 : (retval_2 = retval)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows )) ,
  (PtrArray.seg data 0 (i + 1 ) (app (ptrs) ((cons (retval) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (CharArray.full retval ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (prefix_rows_heap_14 ptrs rows )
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
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = 0) ” 
  &&  “ (prefix_rows_state_14 str_l 0 rows ) ”
  &&  (store_string str_pre str_l )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (PtrArray.seg retval_3 0 0 ptrs )
  **  (PtrArray.undef_seg retval_3 0 retval )
  **  (prefix_rows_heap_14 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (valid_prefixes_14 str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (problem_14_pre_z str_l )) ,
  TT && emp 
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (prefix_rows_state_14 str_l 0 rows ) ”
  &&  (prefix_rows_heap_14 (@nil Z) rows )
).

Definition all_prefixes_entail_wit_2 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) (PreH4 : (retval_2 = retval)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs_2)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows_2 )) ,
  (PtrArray.seg data 0 (i + 1 ) (app (ptrs_2) ((cons (retval) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (CharArray.full retval ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (prefix_rows_heap_14 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) rows ) ”
  &&  (store_string str_pre str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 (i + 1 ) ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) (PreH4 : (retval_2 = retval)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs_2)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows_2 )) ,
  (CharArray.full retval ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (prefix_rows_heap_14 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength ((app (ptrs_2) ((cons (retval) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) rows ) ”
  &&  (prefix_rows_heap_14 (app (ptrs_2) ((cons (retval) ((@nil Z))))) rows )
).

Definition all_prefixes_return_wit_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data_2 <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((Zlength (ptrs)) = i)) (PreH11 : (prefix_rows_state_14 str_l i rows )) ,
  (store_string str_pre str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data_2 0 i ptrs )
  **  (PtrArray.undef_seg data_2 i n )
  **  (prefix_rows_heap_14 ptrs rows )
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
forall (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data_2 <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((Zlength (ptrs)) = i)) (PreH12 : (prefix_rows_state_14 str_l i rows )) ,
  (PtrArray.seg data_2 0 i ptrs )
  **  (prefix_rows_heap_14 ptrs rows )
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
forall (str_pre: Z) (str_l: (@list Z)) (curv: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((Zlength (ptrs)) = i)) (PreH11 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> curv)
  **  (store_string str_pre str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ”
.

Definition all_prefixes_partial_solve_wit_4_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((Zlength (ptrs)) = i)) (PreH11 : (prefix_rows_state_14 str_l i rows )) ,
  (store_string str_pre str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((i + 2 ) > 0) ” 
  &&  “ ((i + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_partial_solve_wit_4 := all_prefixes_partial_solve_wit_4_pure -> all_prefixes_partial_solve_wit_4_aux.

Definition all_prefixes_partial_solve_wit_5_pure := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((Zlength (ptrs)) = i)) (PreH13 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ”
.

Definition all_prefixes_partial_solve_wit_5_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((Zlength (ptrs)) = i)) (PreH13 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (store_string str_pre str_l )
  **  (CharArray.undef_full retval (i + 2 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_partial_solve_wit_5 := all_prefixes_partial_solve_wit_5_pure -> all_prefixes_partial_solve_wit_5_aux.

Definition all_prefixes_partial_solve_wit_6_pure := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : ((Zlength (ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  (CharArray.undef_full retval (i + 2 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ”
.

Definition all_prefixes_partial_solve_wit_6_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : ((string_length (str_l)) <= 100)) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : ((Zlength (ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  (CharArray.undef_full retval (i + 2 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_partial_solve_wit_6 := all_prefixes_partial_solve_wit_6_pure -> all_prefixes_partial_solve_wit_6_aux.

Definition all_prefixes_partial_solve_wit_7_pure := 
(
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < (string_length (str_l)))) (PreH5 : (retval <> 0)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i < n)) (PreH8 : (valid_string str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (n = (string_length (str_l)))) (PreH16 : ((Zlength (ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (ptrs)))))) = ((Zlength (ptrs)) + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (ptrs)))) ) ”
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (ptrs)))) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (ptrs)))))) = ((Zlength (ptrs)) + 1 )) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
).

Definition all_prefixes_partial_solve_wit_7_pure_split_goal_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (ptrs)))) ) ”
.

Definition all_prefixes_partial_solve_wit_7_pure_split_goal_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (ptrs)))))) = ((Zlength (ptrs)) + 1 )) ”
.

Definition all_prefixes_partial_solve_wit_7_pure_split_goal_3 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ”
.

Definition all_prefixes_partial_solve_wit_7_pure_split_goal_4 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (i >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (0 <= i)) (PreH8 : (i < (string_length (str_l)))) (PreH9 : (retval <> 0)) (PreH10 : (0 <= ((string_length (str_l)) + 1 ))) (PreH11 : (i < n)) (PreH12 : (valid_string str_l )) (PreH13 : ((string_length (str_l)) <= 100)) (PreH14 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((Zlength (ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
.

Definition all_prefixes_partial_solve_wit_7_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < (string_length (str_l)))) (PreH5 : (retval <> 0)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (i < n)) (PreH8 : (valid_string str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (n = (string_length (str_l)))) (PreH16 : ((Zlength (ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (ptrs)))))) = ((Zlength (ptrs)) + 1 )) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) ((Zlength (ptrs)))) ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_partial_solve_wit_7 := all_prefixes_partial_solve_wit_7_pure -> all_prefixes_partial_solve_wit_7_aux.

Definition all_prefixes_partial_solve_wit_8_pure := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = retval)) (PreH2 : (0 <= i)) (PreH3 : (0 <= (i + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < (string_length (str_l)))) (PreH6 : (retval <> 0)) (PreH7 : (0 <= ((string_length (str_l)) + 1 ))) (PreH8 : (i < n)) (PreH9 : (valid_string str_l )) (PreH10 : ((string_length (str_l)) <= 100)) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : ((Zlength (ptrs)) = i)) (PreH18 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> retval)
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ”
.

Definition all_prefixes_partial_solve_wit_8_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = retval)) (PreH2 : (0 <= i)) (PreH3 : (0 <= (i + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < (string_length (str_l)))) (PreH6 : (retval <> 0)) (PreH7 : (0 <= ((string_length (str_l)) + 1 ))) (PreH8 : (i < n)) (PreH9 : (valid_string str_l )) (PreH10 : ((string_length (str_l)) <= 100)) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : ((Zlength (ptrs)) = i)) (PreH18 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval_2 = retval) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str_pre (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
  **  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_partial_solve_wit_8 := all_prefixes_partial_solve_wit_8_pure -> all_prefixes_partial_solve_wit_8_aux.

Definition all_prefixes_partial_solve_wit_9 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval_2 = retval)) (PreH4 : (0 <= i)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < (string_length (str_l)))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (i < n)) (PreH11 : (valid_string str_l )) (PreH12 : ((string_length (str_l)) <= 100)) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (n = (string_length (str_l)))) (PreH19 : ((Zlength (ptrs)) = i)) (PreH20 : (prefix_rows_state_14 str_l i rows )) ,
  (store_string str_pre str_l )
  **  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval_2 = retval) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (((retval + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i retval (i + 1 ) (i + 1 ) (i + 2 ) )
  **  (CharArray.full retval (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_partial_solve_wit_10 := 
forall (str_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) (PreH3 : (retval_2 = retval)) (PreH4 : (0 <= i)) (PreH5 : (0 <= (i + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i < (string_length (str_l)))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= ((string_length (str_l)) + 1 ))) (PreH10 : (i < n)) (PreH11 : (valid_string str_l )) (PreH12 : ((string_length (str_l)) <= 100)) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (n = (string_length (str_l)))) (PreH19 : ((Zlength (ptrs)) = i)) (PreH20 : (prefix_rows_state_14 str_l i rows )) ,
  (CharArray.full retval ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg retval ((i + 1 ) + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 ptrs rows )
|--
  “ (0 <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval_2 = retval) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((Zlength (ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i rows ) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (CharArray.full retval ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i ptrs )
  **  (prefix_rows_heap_14 ptrs rows )
.

Definition all_prefixes_which_implies_wit_1 := 
(
forall (str_l: (@list Z)) (i: Z) (str: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) ,
  (store_string str str_l )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ”
  &&  (CharArray.full str (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
) \/
(
forall (str_l: (@list Z)) (i: Z) (str: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) ,
  (CharArray.full str ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (CharArray.full str (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
).

Definition all_prefixes_which_implies_wit_1_split_goal_spatial := 
forall (str_l: (@list Z)) (i: Z) (str: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) ,
  (CharArray.full str ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (CharArray.full str (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
.

Definition all_prefixes_which_implies_wit_2 := 
(
forall (i: Z) (cur: Z) (PreH1 : (0 <= i)) ,
  (CharArray.undef_full cur (i + 2 ) )
|--
  “ (0 <= i) ”
  &&  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
) \/
(
forall (i: Z) (cur: Z) (PreH1 : (0 <= i)) ,
  (CharArray.undef_full cur (i + 2 ) )
|--
  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
).

Definition all_prefixes_which_implies_wit_2_split_goal_spatial := 
forall (i: Z) (cur: Z) (PreH1 : (0 <= i)) ,
  (CharArray.undef_full cur (i + 2 ) )
|--
  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
.

Definition all_prefixes_which_implies_wit_3 := 
(
forall (str_l: (@list Z)) (i: Z) (str: Z) (PreH1 : (0 <= i)) (PreH2 : (i < (string_length (str_l)))) ,
  (CharArray.full str (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < (string_length (str_l))) ”
  &&  (store_string str str_l )
) \/
(
forall (str_l: (@list Z)) (i: Z) (str: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) ,
  (CharArray.full str (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  (CharArray.full str ((string_length (str_l)) + 1 ) (c_string (str_l)) )
).

Definition all_prefixes_which_implies_wit_3_split_goal_spatial := 
forall (str_l: (@list Z)) (i: Z) (str: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < (string_length (str_l)))) ,
  (CharArray.full str (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.seg str (i + 1 ) ((string_length (str_l)) + 1 ) (sublist ((i + 1 )) (((string_length (str_l)) + 1 )) ((c_string (str_l)))) )
|--
  (CharArray.full str ((string_length (str_l)) + 1 ) (c_string (str_l)) )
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
Axiom proof_of_all_prefixes_partial_solve_wit_6_pure : all_prefixes_partial_solve_wit_6_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_6 : all_prefixes_partial_solve_wit_6.
Axiom proof_of_all_prefixes_partial_solve_wit_7_pure : all_prefixes_partial_solve_wit_7_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_7 : all_prefixes_partial_solve_wit_7.
Axiom proof_of_all_prefixes_partial_solve_wit_8_pure : all_prefixes_partial_solve_wit_8_pure.
Axiom proof_of_all_prefixes_partial_solve_wit_8 : all_prefixes_partial_solve_wit_8.
Axiom proof_of_all_prefixes_partial_solve_wit_9 : all_prefixes_partial_solve_wit_9.
Axiom proof_of_all_prefixes_partial_solve_wit_10 : all_prefixes_partial_solve_wit_10.
Axiom proof_of_all_prefixes_which_implies_wit_1 : all_prefixes_which_implies_wit_1.
Axiom proof_of_all_prefixes_which_implies_wit_2 : all_prefixes_which_implies_wit_2.
Axiom proof_of_all_prefixes_which_implies_wit_3 : all_prefixes_which_implies_wit_3.

End VC_Correct.
