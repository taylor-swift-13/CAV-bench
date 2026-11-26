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
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 < i)) (PreH14 : (cur = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 < i)) (PreH14 : (cur = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i = 0)) (PreH14 : (cur = 0)) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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

Definition all_prefixes_safety_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i = 0)) (PreH14 : (cur = 0)) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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

Definition all_prefixes_safety_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_8 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_9 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition all_prefixes_safety_wit_10 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition all_prefixes_safety_wit_11 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition all_prefixes_safety_wit_12 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (cur = (Znth (i) (output_ptrs) (0)))) (PreH13 : ((Zlength (output_rows)) = (i + 1 ))) (PreH14 : ((Zlength (output_ptrs)) = (i + 1 ))) (PreH15 : (prefix_rows_state_14 str_l (i + 1 ) output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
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
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 < 0) ” 
  &&  “ (0 = (Znth ((0 - 1 )) (output_ptrs) (0))) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (prefix_rows_state_14 str_l 0 output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 retval )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (prefix_rows_state_14 str_l 0 output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 retval )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
.

Definition all_prefixes_entail_wit_2_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (i = 0)) (PreH16 : (cur = 0)) (PreH17 : ((Zlength (output_rows_2)) = i)) (PreH18 : ((Zlength (output_ptrs_2)) = i)) (PreH19 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (suffix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (i = 0)) (PreH16 : (cur = 0)) (PreH17 : ((Zlength (output_rows_2)) = i)) (PreH18 : ((Zlength (output_ptrs_2)) = i)) (PreH19 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (suffix: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
).

Definition all_prefixes_entail_wit_2_2 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 < i)) (PreH16 : (cur = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH17 : ((Zlength (output_rows_2)) = i)) (PreH18 : ((Zlength (output_ptrs_2)) = i)) (PreH19 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (suffix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 < i)) (PreH16 : (cur = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH17 : ((Zlength (output_rows_2)) = i)) (PreH18 : ((Zlength (output_ptrs_2)) = i)) (PreH19 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (suffix: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.undef_full retval (i + 1 ) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
).

Definition all_prefixes_entail_wit_3 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (suffix_2: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (retval: Z) (PreH1 : (retval = cur)) (PreH2 : (0 <= (n - i ))) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (cur <> 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((Zlength (output_rows_2)) = i)) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH18 : ((Zlength (suffix_2)) = (n - i ))) (PreH19 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix_2)))) (PreH20 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix_2 )
|--
  EX (suffix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
.

Definition all_prefixes_entail_wit_4 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (suffix_2: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (0 <= (n - i ))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (cur <> 0)) (PreH9 : (0 <= n)) (PreH10 : (n <= 100)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((Zlength (output_rows_2)) = i)) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH18 : ((Zlength (suffix_2)) = (n - i ))) (PreH19 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix_2)))) ,
  (CharArray.full cur ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg cur ((i + 1 ) + 1 ) (i + 2 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix_2 )
|--
  EX (suffix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 2 ) (prefix_row_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (suffix_2: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (0 <= ((i + 1 ) + 1 ))) (PreH2 : (0 <= (n - i ))) (PreH3 : (0 <= (i + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (cur <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((Zlength (output_rows_2)) = i)) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH19 : ((Zlength (suffix_2)) = (n - i ))) (PreH20 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix_2)))) ,
  (CharArray.full cur ((i + 1 ) + 1 ) (app ((prefix_row_payload_14 (str_l) (i))) ((cons (0) ((@nil Z))))) )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix_2)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix_2))) ”
  &&  (prefix_rows_heap_14 output_ptrs_2 output_rows )
  **  (CharArray.full cur (i + 2 ) (prefix_row_14 (str_l) (i)) )
).

Definition all_prefixes_entail_wit_5 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (0 <= (n - i ))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= (i + 2 ))) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (cur <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((Zlength (output_rows_2)) = i)) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH19 : ((Zlength (suffix)) = (n - i ))) (PreH20 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs_2) ((cons (cur) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.full cur (i + 2 ) (prefix_row_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (cur = (Znth (i) (output_ptrs) (0))) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (0 <= (n - i ))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : (0 <= (i + 2 ))) (PreH4 : (valid_string str_l )) (PreH5 : (valid_prefixes_14 str_l )) (PreH6 : ((string_length (str_l)) <= 100)) (PreH7 : (problem_14_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (cur <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 100)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((Zlength (output_rows_2)) = i)) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (prefix_rows_state_14 str_l i output_rows_2 )) (PreH19 : ((Zlength (suffix)) = (n - i ))) (PreH20 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
  **  (CharArray.full cur (i + 2 ) (prefix_row_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (cur = (Znth (i) ((app (output_ptrs_2) ((cons (cur) ((@nil Z)))))) (0))) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (cur) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ”
  &&  (CharArray.full str_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (prefix_rows_heap_14 (app (output_ptrs_2) ((cons (cur) ((@nil Z))))) output_rows )
).

Definition all_prefixes_entail_wit_6 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (i: Z) (cur: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n <= 100)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (cur = (Znth (i) (output_ptrs_2) (0)))) (PreH13 : ((Zlength (output_rows_2)) = (i + 1 ))) (PreH14 : ((Zlength (output_ptrs_2)) = (i + 1 ))) (PreH15 : (prefix_rows_state_14 str_l (i + 1 ) output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs_2 )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs_2 output_rows_2 )
|--
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (cur = (Znth (((i + 1 ) - 1 )) (output_ptrs) (0))) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (prefix_rows_state_14 str_l (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (store_string str_pre str_l )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  (prefix_rows_heap_14 output_ptrs output_rows ))
.

Definition all_prefixes_return_wit_1 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur: Z) (i: Z) (data_2: Z) (out: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data_2 <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 < i)) (PreH14 : (cur = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH15 : ((Zlength (output_rows_2)) = i)) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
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
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (cur: Z) (i: Z) (data_2: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (out <> 0)) (PreH11 : (data_2 <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 < i)) (PreH15 : (cur = (Znth ((i - 1 )) (output_ptrs_2) (0)))) (PreH16 : ((Zlength (output_rows_2)) = i)) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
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

Definition all_prefixes_return_wit_2 := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (cur: Z) (i: Z) (data_2: Z) (out: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data_2 <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i = 0)) (PreH14 : (cur = 0)) (PreH15 : ((Zlength (output_rows_2)) = i)) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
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
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (cur: Z) (i: Z) (data_2: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (valid_prefixes_14 str_l )) (PreH5 : ((string_length (str_l)) <= 100)) (PreH6 : (problem_14_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n <= 100)) (PreH10 : (out <> 0)) (PreH11 : (data_2 <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (i = 0)) (PreH15 : (cur = 0)) (PreH16 : ((Zlength (output_rows_2)) = i)) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (prefix_rows_state_14 str_l i output_rows_2 )) ,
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
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 < i)) (PreH14 : (cur = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 < i)) (PreH14 : (cur = (Znth ((i - 1 )) (output_ptrs) (0)))) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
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
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 < i) ” 
  &&  “ (cur = (Znth ((i - 1 )) (output_ptrs) (0))) ” 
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
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i = 0)) (PreH14 : (cur = 0)) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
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

Definition all_prefixes_partial_solve_wit_5_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (cur: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (valid_prefixes_14 str_l )) (PreH4 : ((string_length (str_l)) <= 100)) (PreH5 : (problem_14_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i = 0)) (PreH14 : (cur = 0)) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (prefix_rows_state_14 str_l i output_rows )) ,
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
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i = 0) ” 
  &&  “ (cur = 0) ” 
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

Definition all_prefixes_partial_solve_wit_5 := all_prefixes_partial_solve_wit_5_pure -> all_prefixes_partial_solve_wit_5_aux.

Definition all_prefixes_partial_solve_wit_6_pure := 
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_rows)))))) = ((Zlength (output_rows)) + 1 )) ”
) \/
(
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (0 <= (n - i ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (valid_string str_l )) (PreH8 : (valid_prefixes_14 str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (problem_14_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (cur <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 100)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i output_rows )) (PreH22 : ((Zlength (suffix)) = (n - i ))) (PreH23 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH24 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_rows)))))) = ((Zlength (output_rows)) + 1 )) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ”
).

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_1 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (0 <= (n - i ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (valid_string str_l )) (PreH8 : (valid_prefixes_14 str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (problem_14_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (cur <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 100)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i output_rows )) (PreH22 : ((Zlength (suffix)) = (n - i ))) (PreH23 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH24 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_rows)))))) = ((Zlength (output_rows)) + 1 )) ”
.

Definition all_prefixes_partial_solve_wit_6_pure_split_goal_2 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (0 <= (n - i ))) (PreH6 : (0 <= (i + 1 ))) (PreH7 : (valid_string str_l )) (PreH8 : (valid_prefixes_14 str_l )) (PreH9 : ((string_length (str_l)) <= 100)) (PreH10 : (problem_14_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (cur <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 100)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (prefix_rows_state_14 str_l i output_rows )) (PreH22 : ((Zlength (suffix)) = (n - i ))) (PreH23 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH24 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ”
.

Definition all_prefixes_partial_solve_wit_6_aux := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) (PreH18 : (all_ascii (prefix_row_payload_14 (str_l) (i)) )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) (i)))) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((prefix_row_payload_14 (str_l) ((Zlength (output_rows)))))) = ((Zlength (output_rows)) + 1 )) ” 
  &&  “ (0 <= (n - i )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ” 
  &&  “ (all_ascii (prefix_row_payload_14 (str_l) (i)) ) ”
  &&  (CharArray.undef_full cur (i + 1 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
.

Definition all_prefixes_partial_solve_wit_6 := all_prefixes_partial_solve_wit_6_pure -> all_prefixes_partial_solve_wit_6_aux.

Definition all_prefixes_partial_solve_wit_7 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.undef_seg cur (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (0 <= (n - i )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ”
  &&  (((cur + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i cur (i + 1 ) (i + 1 ) (i + 2 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
.

Definition all_prefixes_partial_solve_wit_8 := 
forall (str_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (suffix: (@list Z)) (n: Z) (cur: Z) (out: Z) (data: Z) (i: Z) (PreH1 : (valid_string str_l )) (PreH2 : (valid_prefixes_14 str_l )) (PreH3 : ((string_length (str_l)) <= 100)) (PreH4 : (problem_14_pre_z str_l )) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (cur <> 0)) (PreH7 : (0 <= n)) (PreH8 : (n <= 100)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (prefix_rows_state_14 str_l i output_rows )) (PreH16 : ((Zlength (suffix)) = (n - i ))) (PreH17 : ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i n )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 2 ) (prefix_row_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
|--
  “ (0 <= (n - i )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (i + 2 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (valid_prefixes_14 str_l ) ” 
  &&  “ ((string_length (str_l)) <= 100) ” 
  &&  “ (problem_14_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (prefix_rows_state_14 str_l i output_rows ) ” 
  &&  “ ((Zlength (suffix)) = (n - i )) ” 
  &&  “ ((c_string (str_l)) = (app ((prefix_row_payload_14 (str_l) (i))) (suffix))) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (prefix_rows_heap_14 output_ptrs output_rows )
  **  (CharArray.full cur (i + 2 ) (prefix_row_14 (str_l) (i)) )
  **  (CharArray.full str_pre (i + 1 ) (prefix_row_payload_14 (str_l) (i)) )
  **  (CharArray.full (str_pre + ((i + 1 ) * sizeof(CHAR) ) ) (n - i ) suffix )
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
