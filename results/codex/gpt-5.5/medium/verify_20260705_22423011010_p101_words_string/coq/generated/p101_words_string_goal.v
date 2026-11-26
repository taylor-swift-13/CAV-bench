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
Require Import p101_words_string.
Local Open Scope sac.
Require Import ptr_array2_strategy_goal.
Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function words_string -----*)

Definition words_string_safety_wit_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) ,
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_3 := 
forall (s_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_4 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_5 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition words_string_safety_wit_6 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_7 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_8 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_9 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_10 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_11 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH17 : ((Zlength (rows)) <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= (n + 1 ))) (PreH22 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition words_string_safety_wit_12 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition words_string_safety_wit_13 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_14 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_15 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_16 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_17 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_18 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_19 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_20 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_21 := 
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH21 : ((Zlength (rows)) <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= (n + 1 ))) (PreH26 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_22 := 
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : ((-1) <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH22 : ((Zlength (rows)) <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= (n + 1 ))) (PreH27 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_23 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH23 : ((Zlength (rows)) <= i)) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_24 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (len = (i - start ))) (PreH19 : (0 <= k)) (PreH20 : (k <= len)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows)))) (PreH23 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH24 : ((Zlength (rows)) <= i)) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_25 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH23 : ((Zlength (rows)) <= i)) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_26 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_27 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (out_size = ((Zlength (rows)) + 1 ))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_28 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (out_size = ((Zlength (rows)) + 1 ))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_29 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_30 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (old_start: Z) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (i: Z) (out_size: Z) (start: Z) (len: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= out_size)) (PreH15 : (start = (-1))) (PreH16 : (0 <= old_start)) (PreH17 : (old_start < i)) (PreH18 : (len = (i - old_start ))) (PreH19 : (out_size = ((Zlength (rows)) + 1 ))) (PreH20 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH21 : ((Zlength (rows)) <= i)) (PreH22 : (split_scan_state_101 str_l i old_start rows )) (PreH23 : (split_scan_state_101 str_l (i + 1 ) start (app (rows) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 (app (ptrs) ((cons (w) ((@nil Z))))) (app (rows) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_31 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_32 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_33 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_34 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_35 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH17 : ((Zlength (rows)) <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= (n + 1 ))) (PreH22 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_36 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition words_string_safety_wit_37 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition words_string_safety_wit_38 := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_39 := 
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_40 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH21 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_41 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH22 : (split_scan_state_101 str_l n start rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_42 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH21 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_43 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
).

Definition words_string_safety_wit_43_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ”
.

Definition words_string_safety_wit_43_split_goal_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_44 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (out_size = ((Zlength (rows)) + 1 ))) (PreH16 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH17 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_45 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (out_size = ((Zlength (rows)) + 1 ))) (PreH16 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH17 : (split_scan_state_101 str_l n start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_entail_wit_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  TT && emp 
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (rows))) ” 
  &&  “ ((Zlength ((@nil Z))) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) rows ) ”
  &&  (words_rows_heap_101 (@nil Z) rows )
).

Definition words_string_entail_wit_2_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= (n + 1 ))) (PreH26 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= (n + 1 ))) (PreH26 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_2_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : ((-1) <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH22 : ((Zlength (rows_2)) <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= (n + 1 ))) (PreH27 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : ((-1) <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH22 : ((Zlength (rows_2)) <= i)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= (n + 1 ))) (PreH27 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_3 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (len = (i - start ))) (PreH19 : (0 <= k)) (PreH20 : (k <= len)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows_2)))) (PreH23 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH24 : ((Zlength (rows_2)) <= i)) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (len = (i - start ))) (PreH19 : (0 <= k)) (PreH20 : (k <= len)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows_2)))) (PreH23 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH24 : ((Zlength (rows_2)) <= i)) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_4 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (len = (i - start ))) (PreH19 : (0 <= k)) (PreH20 : (k <= len)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size = (Zlength (rows_2)))) (PreH23 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH24 : ((Zlength (rows_2)) <= i)) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
) \/
(
forall (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (w <> 0)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (len = (i - start ))) (PreH20 : (0 <= k)) (PreH21 : (k <= len)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size = (Zlength (rows_2)))) (PreH24 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH25 : ((Zlength (rows_2)) <= i)) (PreH26 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
).

Definition words_string_entail_wit_5 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((word_row_101 (str_l) (start) (i)) = (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_6 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (split_scan_state_101 str_l i start rows_2 )) ,
  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (words_rows_heap_101 ptrs rows )
).

Definition words_string_entail_wit_7 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ ((out_size + 1 ) = ((Zlength (rows)) + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
.

Definition words_string_entail_wit_8 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (len = (i - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z)))  (old_start: Z) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= old_start) ” 
  &&  “ (old_start < i) ” 
  &&  “ (len = (i - old_start )) ” 
  &&  “ (out_size = ((Zlength (rows)) + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i old_start rows ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) (app (rows) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 (app (ptrs) ((cons (w) ((@nil Z))))) (app (rows) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (len = (i - start ))) (PreH19 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (i))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z)))  (old_start: Z) ,
  “ ((app (ptrs_2) ((cons (w) ((@nil Z))))) = (app (ptrs) ((cons (w) ((@nil Z)))))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (0 <= old_start) ” 
  &&  “ (old_start < i) ” 
  &&  “ (len = (i - old_start )) ” 
  &&  “ (out_size = ((Zlength (rows)) + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i old_start rows ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) (app (rows) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) ) ”
  &&  (words_rows_heap_101 (app (ptrs) ((cons (w) ((@nil Z))))) (app (rows) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )
).

Definition words_string_entail_wit_9_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (old_start: Z) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (i: Z) (out_size: Z) (start: Z) (len: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= out_size)) (PreH15 : (start = (-1))) (PreH16 : (0 <= old_start)) (PreH17 : (old_start < i)) (PreH18 : (len = (i - old_start ))) (PreH19 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (split_scan_state_101 str_l i old_start rows_2 )) (PreH23 : (split_scan_state_101 str_l (i + 1 ) start (app (rows_2) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 (app (ptrs_2) ((cons (w) ((@nil Z))))) (app (rows_2) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (old_start: Z) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (i: Z) (out_size: Z) (start: Z) (len: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= out_size)) (PreH16 : (start = (-1))) (PreH17 : (0 <= old_start)) (PreH18 : (old_start < i)) (PreH19 : (len = (i - old_start ))) (PreH20 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH21 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH22 : ((Zlength (rows_2)) <= i)) (PreH23 : (split_scan_state_101 str_l i old_start rows_2 )) (PreH24 : (split_scan_state_101 str_l (i + 1 ) start (app (rows_2) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )) ,
  (words_rows_heap_101 (app (ptrs_2) ((cons (w) ((@nil Z))))) (app (rows_2) ((cons ((word_row_101 (str_l) (old_start) (i))) ((@nil (@list Z)))))) )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength ((app (ptrs_2) ((cons (w) ((@nil Z))))))) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  (words_rows_heap_101 (app (ptrs_2) ((cons (w) ((@nil Z))))) rows )
).

Definition words_string_entail_wit_9_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_9_3 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH4 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= (n + 1 ))) (PreH26 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_9_4 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH4 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= (n + 1 ))) (PreH26 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_9_5 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH4 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH5 : (i < n)) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH21 : ((Zlength (rows_2)) <= i)) (PreH22 : (0 <= ch)) (PreH23 : (ch <= 127)) (PreH24 : (0 <= len)) (PreH25 : (len <= (n + 1 ))) (PreH26 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_10 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH20 : ((Zlength (rows_2)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_11 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH22 : (split_scan_state_101 str_l n start rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH22 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_12 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (0 <= k)) (PreH18 : (k <= len)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH22 : (split_scan_state_101 str_l n start rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (w <> 0)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= start)) (PreH16 : (start < n)) (PreH17 : (len = (n - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH23 : (split_scan_state_101 str_l n start rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
).

Definition words_string_entail_wit_13 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH18 : (split_scan_state_101 str_l n start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (x: Z)  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs_2)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> x)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_14 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH18 : (split_scan_state_101 str_l n start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |-> w)
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (words_rows_heap_101 ptrs rows )
).

Definition words_string_entail_wit_15 := 
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH18 : (split_scan_state_101 str_l n start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ ((out_size + 1 ) = ((Zlength (rows)) + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
.

Definition words_string_entail_wit_16_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH18 : ((Zlength (rows_2)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (rows = (words_output_rows_101 (str_l))) ” 
  &&  “ (problem_101_spec_z str_l rows ) ” 
  &&  “ ((Zlength (rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  “ ((Zlength (ptrs_2)) = (Zlength ((words_output_rows_101 (str_l))))) ” 
  &&  “ (out_size = (Zlength ((words_output_rows_101 (str_l))))) ” 
  &&  “ ((Zlength ((words_output_rows_101 (str_l)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (problem_101_spec_z str_l (words_output_rows_101 (str_l)) ) ”
  &&  (words_rows_heap_101 ptrs_2 (words_output_rows_101 (str_l)) )
).

Definition words_string_entail_wit_16_1_split_goal_1 := 
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  “ ((Zlength (ptrs_2)) = (Zlength ((words_output_rows_101 (str_l))))) ”
.

Definition words_string_entail_wit_16_1_split_goal_2 := 
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  “ (out_size = (Zlength ((words_output_rows_101 (str_l))))) ”
.

Definition words_string_entail_wit_16_1_split_goal_3 := 
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  “ ((Zlength ((words_output_rows_101 (str_l)))) <= ((string_length (str_l)) + 1 )) ”
.

Definition words_string_entail_wit_16_1_split_goal_4 := 
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  “ (problem_101_spec_z str_l (words_output_rows_101 (str_l)) ) ”
.

Definition words_string_entail_wit_16_1_split_goal_spatial := 
forall (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : ((Zlength (rows_2)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (words_rows_heap_101 ptrs_2 (words_output_rows_101 (str_l)) )
.

Definition words_string_entail_wit_16_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= start)) (PreH13 : (start < n)) (PreH14 : (len = (n - start ))) (PreH15 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH16 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH17 : (split_scan_state_101 str_l n start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  EX (ptrs: (@list Z))  (rows: (@list (@list Z))) ,
  “ (rows = (words_output_rows_101 (str_l))) ” 
  &&  “ (problem_101_spec_z str_l rows ) ” 
  &&  “ ((Zlength (rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength ((app (ptrs_2) ((cons (w) ((@nil Z))))))) = (Zlength ((words_output_rows_101 (str_l))))) ” 
  &&  “ (out_size = (Zlength ((words_output_rows_101 (str_l))))) ” 
  &&  “ ((Zlength ((words_output_rows_101 (str_l)))) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (problem_101_spec_z str_l (words_output_rows_101 (str_l)) ) ”
  &&  (words_rows_heap_101 (app (ptrs_2) ((cons (w) ((@nil Z))))) (words_output_rows_101 (str_l)) )
).

Definition words_string_entail_wit_16_2_split_goal_1 := 
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength ((app (ptrs_2) ((cons (w) ((@nil Z))))))) = (Zlength ((words_output_rows_101 (str_l))))) ”
.

Definition words_string_entail_wit_16_2_split_goal_2 := 
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ (out_size = (Zlength ((words_output_rows_101 (str_l))))) ”
.

Definition words_string_entail_wit_16_2_split_goal_3 := 
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength ((words_output_rows_101 (str_l)))) <= ((string_length (str_l)) + 1 )) ”
.

Definition words_string_entail_wit_16_2_split_goal_4 := 
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  “ (problem_101_spec_z str_l (words_output_rows_101 (str_l)) ) ”
.

Definition words_string_entail_wit_16_2_split_goal_spatial := 
forall (str_l: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (ch: Z) (start: Z) (len: Z) (out_size: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (w <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : (len = (n - start ))) (PreH17 : (out_size = ((Zlength (rows_2)) + 1 ))) (PreH18 : ((Zlength (ptrs_2)) = (Zlength (rows_2)))) (PreH19 : (split_scan_state_101 str_l n start rows_2 )) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
  **  (CharArray.full w (len + 1 ) (app ((word_payload_101 (str_l) (start) (n))) ((cons (0) ((@nil Z))))) )
|--
  (words_rows_heap_101 (app (ptrs_2) ((cons (w) ((@nil Z))))) (words_output_rows_101 (str_l)) )
.

Definition words_string_return_wit_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (out: Z) (data_2: Z) (start: Z) (ch: Z) (len: Z) (PreH1 : (rows = (words_output_rows_101 (str_l)))) (PreH2 : (problem_101_spec_z str_l rows )) (PreH3 : ((Zlength (rows)) <= ((string_length (str_l)) + 1 ))) (PreH4 : (out_size = (Zlength (rows)))) (PreH5 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH6 : (valid_string str_l )) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data_2 <> 0)) (PreH14 : (start = (-1))) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= (n + 1 ))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data_2 0 out_size ptrs )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (out: Z) (data_2: Z) (start: Z) (ch: Z) (len: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (rows = (words_output_rows_101 (str_l)))) (PreH3 : (problem_101_spec_z str_l rows )) (PreH4 : ((Zlength (rows)) <= ((string_length (str_l)) + 1 ))) (PreH5 : (out_size = (Zlength (rows)))) (PreH6 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data_2 <> 0)) (PreH15 : (start = (-1))) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= (n + 1 ))) ,
  (PtrArray.seg data_2 0 out_size ptrs )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_partial_solve_wit_1_pure := 
forall (s_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_1_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (PreH1 : (valid_string str_l )) (PreH2 : (all_ascii str_l )) (PreH3 : (valid_words_input_101 str_l )) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (problem_101_pre_z str_l )) ,
  (store_string s_pre str_l )
|--
  “ (valid_string str_l ) ” 
  &&  “ ((string_length (str_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ”
  &&  (store_string s_pre str_l )
.

Definition words_string_partial_solve_wit_1 := words_string_partial_solve_wit_1_pure -> words_string_partial_solve_wit_1_aux.

Definition words_string_partial_solve_wit_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str_l)))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) ,
  (store_string s_pre str_l )
|--
  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition words_string_partial_solve_wit_3_pure := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_3_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (str_l)))) (PreH3 : (0 <= ((string_length (str_l)) + 1 ))) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) ,
  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
.

Definition words_string_partial_solve_wit_3 := words_string_partial_solve_wit_3_pure -> words_string_partial_solve_wit_3_aux.

Definition words_string_partial_solve_wit_4_pure := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_4_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (valid_string str_l )) (PreH5 : (all_ascii str_l )) (PreH6 : (valid_words_input_101 str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH19 : ((Zlength (rows)) <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= (n + 1 ))) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_4 := words_string_partial_solve_wit_4_pure -> words_string_partial_solve_wit_4_aux.

Definition words_string_partial_solve_wit_5_pure := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_5_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH20 : ((Zlength (rows)) <= i)) (PreH21 : (0 <= ch)) (PreH22 : (ch <= 127)) (PreH23 : (0 <= len)) (PreH24 : (len <= (n + 1 ))) (PreH25 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_5 := words_string_partial_solve_wit_5_pure -> words_string_partial_solve_wit_5_aux.

Definition words_string_partial_solve_wit_6 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH23 : ((Zlength (rows)) <= i)) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_7 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = (i - start ))) (PreH18 : (0 <= k)) (PreH19 : (k <= len)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH23 : ((Zlength (rows)) <= i)) (PreH24 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_8_pure := 
forall (s_pre: Z) (str_l: (@list Z)) (w: Z) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_8_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (len: Z) (ch: Z) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (i: Z) (start: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (valid_string str_l )) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (problem_101_pre_z str_l )) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH18 : ((Zlength (rows)) <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= (n + 1 ))) (PreH23 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ ((Zlength (rows)) <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= (n + 1 )) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_8 := words_string_partial_solve_wit_8_pure -> words_string_partial_solve_wit_8_aux.

Definition words_string_partial_solve_wit_9 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH21 : (split_scan_state_101 str_l n start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_10 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (ch: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (valid_string str_l )) (PreH3 : (all_ascii str_l )) (PreH4 : (valid_words_input_101 str_l )) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (w <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= start)) (PreH14 : (start < n)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= k)) (PreH17 : (k <= len)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : ((Zlength (ptrs)) = (Zlength (rows)))) (PreH21 : (split_scan_state_101 str_l n start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ ((Zlength (ptrs)) = (Zlength (rows))) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_words_string_safety_wit_1 : words_string_safety_wit_1.
Axiom proof_of_words_string_safety_wit_2 : words_string_safety_wit_2.
Axiom proof_of_words_string_safety_wit_3 : words_string_safety_wit_3.
Axiom proof_of_words_string_safety_wit_4 : words_string_safety_wit_4.
Axiom proof_of_words_string_safety_wit_5 : words_string_safety_wit_5.
Axiom proof_of_words_string_safety_wit_6 : words_string_safety_wit_6.
Axiom proof_of_words_string_safety_wit_7 : words_string_safety_wit_7.
Axiom proof_of_words_string_safety_wit_8 : words_string_safety_wit_8.
Axiom proof_of_words_string_safety_wit_9 : words_string_safety_wit_9.
Axiom proof_of_words_string_safety_wit_10 : words_string_safety_wit_10.
Axiom proof_of_words_string_safety_wit_11 : words_string_safety_wit_11.
Axiom proof_of_words_string_safety_wit_12 : words_string_safety_wit_12.
Axiom proof_of_words_string_safety_wit_13 : words_string_safety_wit_13.
Axiom proof_of_words_string_safety_wit_14 : words_string_safety_wit_14.
Axiom proof_of_words_string_safety_wit_15 : words_string_safety_wit_15.
Axiom proof_of_words_string_safety_wit_16 : words_string_safety_wit_16.
Axiom proof_of_words_string_safety_wit_17 : words_string_safety_wit_17.
Axiom proof_of_words_string_safety_wit_18 : words_string_safety_wit_18.
Axiom proof_of_words_string_safety_wit_19 : words_string_safety_wit_19.
Axiom proof_of_words_string_safety_wit_20 : words_string_safety_wit_20.
Axiom proof_of_words_string_safety_wit_21 : words_string_safety_wit_21.
Axiom proof_of_words_string_safety_wit_22 : words_string_safety_wit_22.
Axiom proof_of_words_string_safety_wit_23 : words_string_safety_wit_23.
Axiom proof_of_words_string_safety_wit_24 : words_string_safety_wit_24.
Axiom proof_of_words_string_safety_wit_25 : words_string_safety_wit_25.
Axiom proof_of_words_string_safety_wit_26 : words_string_safety_wit_26.
Axiom proof_of_words_string_safety_wit_27 : words_string_safety_wit_27.
Axiom proof_of_words_string_safety_wit_28 : words_string_safety_wit_28.
Axiom proof_of_words_string_safety_wit_29 : words_string_safety_wit_29.
Axiom proof_of_words_string_safety_wit_30 : words_string_safety_wit_30.
Axiom proof_of_words_string_safety_wit_31 : words_string_safety_wit_31.
Axiom proof_of_words_string_safety_wit_32 : words_string_safety_wit_32.
Axiom proof_of_words_string_safety_wit_33 : words_string_safety_wit_33.
Axiom proof_of_words_string_safety_wit_34 : words_string_safety_wit_34.
Axiom proof_of_words_string_safety_wit_35 : words_string_safety_wit_35.
Axiom proof_of_words_string_safety_wit_36 : words_string_safety_wit_36.
Axiom proof_of_words_string_safety_wit_37 : words_string_safety_wit_37.
Axiom proof_of_words_string_safety_wit_38 : words_string_safety_wit_38.
Axiom proof_of_words_string_safety_wit_39 : words_string_safety_wit_39.
Axiom proof_of_words_string_safety_wit_40 : words_string_safety_wit_40.
Axiom proof_of_words_string_safety_wit_41 : words_string_safety_wit_41.
Axiom proof_of_words_string_safety_wit_42 : words_string_safety_wit_42.
Axiom proof_of_words_string_safety_wit_43 : words_string_safety_wit_43.
Axiom proof_of_words_string_safety_wit_44 : words_string_safety_wit_44.
Axiom proof_of_words_string_safety_wit_45 : words_string_safety_wit_45.
Axiom proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Axiom proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Axiom proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Axiom proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Axiom proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Axiom proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Axiom proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
Axiom proof_of_words_string_entail_wit_7 : words_string_entail_wit_7.
Axiom proof_of_words_string_entail_wit_8 : words_string_entail_wit_8.
Axiom proof_of_words_string_entail_wit_9_1 : words_string_entail_wit_9_1.
Axiom proof_of_words_string_entail_wit_9_2 : words_string_entail_wit_9_2.
Axiom proof_of_words_string_entail_wit_9_3 : words_string_entail_wit_9_3.
Axiom proof_of_words_string_entail_wit_9_4 : words_string_entail_wit_9_4.
Axiom proof_of_words_string_entail_wit_9_5 : words_string_entail_wit_9_5.
Axiom proof_of_words_string_entail_wit_10 : words_string_entail_wit_10.
Axiom proof_of_words_string_entail_wit_11 : words_string_entail_wit_11.
Axiom proof_of_words_string_entail_wit_12 : words_string_entail_wit_12.
Axiom proof_of_words_string_entail_wit_13 : words_string_entail_wit_13.
Axiom proof_of_words_string_entail_wit_14 : words_string_entail_wit_14.
Axiom proof_of_words_string_entail_wit_15 : words_string_entail_wit_15.
Axiom proof_of_words_string_entail_wit_16_1 : words_string_entail_wit_16_1.
Axiom proof_of_words_string_entail_wit_16_2 : words_string_entail_wit_16_2.
Axiom proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Axiom proof_of_words_string_partial_solve_wit_1_pure : words_string_partial_solve_wit_1_pure.
Axiom proof_of_words_string_partial_solve_wit_1 : words_string_partial_solve_wit_1.
Axiom proof_of_words_string_partial_solve_wit_2 : words_string_partial_solve_wit_2.
Axiom proof_of_words_string_partial_solve_wit_3_pure : words_string_partial_solve_wit_3_pure.
Axiom proof_of_words_string_partial_solve_wit_3 : words_string_partial_solve_wit_3.
Axiom proof_of_words_string_partial_solve_wit_4_pure : words_string_partial_solve_wit_4_pure.
Axiom proof_of_words_string_partial_solve_wit_4 : words_string_partial_solve_wit_4.
Axiom proof_of_words_string_partial_solve_wit_5_pure : words_string_partial_solve_wit_5_pure.
Axiom proof_of_words_string_partial_solve_wit_5 : words_string_partial_solve_wit_5.
Axiom proof_of_words_string_partial_solve_wit_6 : words_string_partial_solve_wit_6.
Axiom proof_of_words_string_partial_solve_wit_7 : words_string_partial_solve_wit_7.
Axiom proof_of_words_string_partial_solve_wit_8_pure : words_string_partial_solve_wit_8_pure.
Axiom proof_of_words_string_partial_solve_wit_8 : words_string_partial_solve_wit_8.
Axiom proof_of_words_string_partial_solve_wit_9 : words_string_partial_solve_wit_9.
Axiom proof_of_words_string_partial_solve_wit_10 : words_string_partial_solve_wit_10.

End VC_Correct.
