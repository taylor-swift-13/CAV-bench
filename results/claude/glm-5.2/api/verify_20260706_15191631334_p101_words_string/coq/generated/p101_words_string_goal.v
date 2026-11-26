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
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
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
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= (n + 1 ))) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 < w)) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= (n + 1 ))) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (w = 0)) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_13 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_14 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_15 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_16 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_17 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_18 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_19 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_20 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_21 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_22 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_23 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_24 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_25 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_26 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_27 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_28 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_29 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_30 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_31 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len <= n)) (PreH16 : (w = 0)) (PreH17 : ((Zlength (ptrs)) = out_size)) (PreH18 : ((Zlength (rows)) = out_size)) (PreH19 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_32 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len <= n)) (PreH16 : (0 < w)) (PreH17 : ((Zlength (ptrs)) = out_size)) (PreH18 : ((Zlength (rows)) = out_size)) (PreH19 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_33 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 < w)) (PreH18 : ((Zlength (ptrs)) = out_size)) (PreH19 : ((Zlength (rows)) = out_size)) (PreH20 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_34 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (w = 0)) (PreH18 : ((Zlength (ptrs)) = out_size)) (PreH19 : ((Zlength (rows)) = out_size)) (PreH20 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_35 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (i - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) (PreH16 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH17 : ((Zlength (w_prefix)) = k)) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_36 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (i - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (n + 1 ))) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) (PreH17 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH18 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_37 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (i - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) (PreH16 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH17 : ((Zlength (w_prefix)) = k)) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_38 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (i: Z) (n: Z) (out_size: Z) (ch: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= start)) (PreH12 : (start < i)) (PreH13 : (len = (i - start ))) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) (PreH17 : (w_full = (word_row_101 (str_l) (start) (i)))) (PreH18 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_39 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (i: Z) (n: Z) (out_size: Z) (ch: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= start)) (PreH12 : (start < i)) (PreH13 : (len = (i - start ))) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) (PreH17 : (w_full = (word_row_101 (str_l) (start) (i)))) (PreH18 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_40 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (i: Z) (n: Z) (out_size: Z) (ch: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= start)) (PreH12 : (start < i)) (PreH13 : (len = (i - start ))) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) (PreH17 : (w_full = (word_row_101 (str_l) (start) (i)))) (PreH18 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_41 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_42 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_43 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (i: Z) (n: Z) (out_size: Z) (ch: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= start)) (PreH12 : (start < i)) (PreH13 : (len = (i - start ))) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) (PreH17 : (w_full = (word_row_101 (str_l) (start) (i)))) (PreH18 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_44 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_45 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_46 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_47 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_48 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_49 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_50 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_51 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_52 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= (n + 1 ))) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 < w)) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_53 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= (n + 1 ))) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (w = 0)) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_54 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_55 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_56 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_57 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_58 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_59 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_60 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_61 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_62 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (n - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : ((Zlength (ptrs)) = out_size)) (PreH12 : ((Zlength (rows)) = out_size)) (PreH13 : (split_scan_state_101 str_l n start rows )) (PreH14 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH15 : ((Zlength (w_prefix)) = k)) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_63 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (n - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : ((Zlength (ptrs)) = out_size)) (PreH13 : ((Zlength (rows)) = out_size)) (PreH14 : (split_scan_state_101 str_l n start rows )) (PreH15 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH16 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_64 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (n - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : ((Zlength (ptrs)) = out_size)) (PreH12 : ((Zlength (rows)) = out_size)) (PreH13 : (split_scan_state_101 str_l n start rows )) (PreH14 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH15 : ((Zlength (w_prefix)) = k)) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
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

Definition words_string_safety_wit_65 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (n: Z) (out_size: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= n)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : ((Zlength (ptrs)) = out_size)) (PreH11 : ((Zlength (rows)) = out_size)) (PreH12 : (split_scan_state_101 str_l n start rows )) (PreH13 : (w_full = (word_row_101 (str_l) (start) (n)))) (PreH14 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_66 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (n: Z) (out_size: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= n)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : ((Zlength (ptrs)) = out_size)) (PreH11 : ((Zlength (rows)) = out_size)) (PreH12 : (split_scan_state_101 str_l n start rows )) (PreH13 : (w_full = (word_row_101 (str_l) (start) (n)))) (PreH14 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_67 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (n: Z) (out_size: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= n)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : ((Zlength (ptrs)) = out_size)) (PreH11 : ((Zlength (rows)) = out_size)) (PreH12 : (split_scan_state_101 str_l n start rows )) (PreH13 : (w_full = (word_row_101 (str_l) (start) (n)))) (PreH14 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_entail_wit_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 < 0) ” 
  &&  “ ((Zlength (ptrs)) = 0) ” 
  &&  “ ((Zlength (rows)) = 0) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength (ptrs)) = 0) ” 
  &&  “ ((Zlength (rows)) = 0) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_2_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len <= n)) (PreH16 : (w = 0)) (PreH17 : ((Zlength (ptrs_2)) = out_size)) (PreH18 : ((Zlength (rows_2)) = out_size)) (PreH19 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength (w_prefix)) = 0) ”
  &&  (CharArray.full retval 0 w_prefix )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH7 : (i < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (n + 1 ))) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : ((Zlength (ptrs_2)) = out_size)) (PreH20 : ((Zlength (rows_2)) = out_size)) (PreH21 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ ((@nil Z) = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_2_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len <= n)) (PreH16 : (0 < w)) (PreH17 : ((Zlength (ptrs_2)) = out_size)) (PreH18 : ((Zlength (rows_2)) = out_size)) (PreH19 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength (w_prefix)) = 0) ”
  &&  (CharArray.full retval 0 w_prefix )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH7 : (i < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (n + 1 ))) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 < w)) (PreH19 : ((Zlength (ptrs_2)) = out_size)) (PreH20 : ((Zlength (rows_2)) = out_size)) (PreH21 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ ((@nil Z) = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_2_3 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 < w)) (PreH18 : ((Zlength (ptrs_2)) = out_size)) (PreH19 : ((Zlength (rows_2)) = out_size)) (PreH20 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength (w_prefix)) = 0) ”
  &&  (CharArray.full retval 0 w_prefix )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= (n + 1 ))) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 < w)) (PreH20 : ((Zlength (ptrs_2)) = out_size)) (PreH21 : ((Zlength (rows_2)) = out_size)) (PreH22 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ ((@nil Z) = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_2_4 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (w = 0)) (PreH18 : ((Zlength (ptrs_2)) = out_size)) (PreH19 : ((Zlength (rows_2)) = out_size)) (PreH20 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength (w_prefix)) = 0) ”
  &&  (CharArray.full retval 0 w_prefix )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= (n + 1 ))) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : ((Zlength (ptrs_2)) = out_size)) (PreH21 : ((Zlength (rows_2)) = out_size)) (PreH22 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ ((@nil Z) = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_3 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix_2: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (i - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (n + 1 ))) (PreH14 : ((Zlength (ptrs_2)) = out_size)) (PreH15 : ((Zlength (rows_2)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows_2 )) (PreH17 : (w_prefix_2 = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH18 : ((Zlength (w_prefix_2)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix_2) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ ((Zlength (w_prefix)) = (k + 1 )) ”
  &&  (CharArray.full w (k + 1 ) w_prefix )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (w_prefix_2: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (i - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (n + 1 ))) (PreH14 : ((Zlength (ptrs_2)) = out_size)) (PreH15 : ((Zlength (rows_2)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows_2 )) (PreH17 : (w_prefix_2 = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH18 : ((Zlength (w_prefix_2)) = k)) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((app (w_prefix_2) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ ((Zlength ((word_payload_101 (str_l) (start) ((start + (k + 1 ) ))))) = (k + 1 )) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_4 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (i - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (n + 1 ))) (PreH14 : ((Zlength (ptrs_2)) = out_size)) (PreH15 : ((Zlength (rows_2)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows_2 )) (PreH17 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH18 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_full: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z))  (ch: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_full = (word_row_101 (str_l) (start) (i))) ” 
  &&  “ ((Zlength (w_full)) = (len + 1 )) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (w: Z) (w_prefix: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (len = (i - start ))) (PreH7 : (0 <= start)) (PreH8 : (start < i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= (n + 1 ))) (PreH15 : ((Zlength (ptrs_2)) = out_size)) (PreH16 : ((Zlength (rows_2)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows_2 )) (PreH18 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH19 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z)))  (ch: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ ((Zlength ((word_row_101 (str_l) (start) (i)))) = (len + 1 )) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_5_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (w_full: (@list Z)) (i: Z) (n: Z) (out_size: Z) (ch: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= start)) (PreH12 : (start < i)) (PreH13 : (len = (i - start ))) (PreH14 : ((Zlength (ptrs_2)) = out_size)) (PreH15 : ((Zlength (rows_2)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows_2 )) (PreH17 : (w_full = (word_row_101 (str_l) (start) (i)))) (PreH18 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (rows)) = (out_size + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (rows)) = (out_size + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs_2)) = out_size)) (PreH16 : ((Zlength (rows_2)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_3 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs_2)) = out_size)) (PreH16 : ((Zlength (rows_2)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_4 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_5 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_6 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_7 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_8 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_5_9 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_6_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength (w_prefix)) = 0) ”
  &&  (CharArray.full retval 0 w_prefix )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (ch >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : (i >= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 < w)) (PreH18 : ((Zlength (ptrs_2)) = out_size)) (PreH19 : ((Zlength (rows_2)) = out_size)) (PreH20 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ ((@nil Z) = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_6_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs_2)) = out_size)) (PreH17 : ((Zlength (rows_2)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength (w_prefix)) = 0) ”
  &&  (CharArray.full retval 0 w_prefix )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (ch >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : (i >= n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (w = 0)) (PreH18 : ((Zlength (ptrs_2)) = out_size)) (PreH19 : ((Zlength (rows_2)) = out_size)) (PreH20 : (split_scan_state_101 str_l i start rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ ((@nil Z) = (word_payload_101 (str_l) (start) ((start + 0 )))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_7 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix_2: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (n - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : ((Zlength (ptrs_2)) = out_size)) (PreH13 : ((Zlength (rows_2)) = out_size)) (PreH14 : (split_scan_state_101 str_l n start rows_2 )) (PreH15 : (w_prefix_2 = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH16 : ((Zlength (w_prefix_2)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix_2) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_prefix: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ ((Zlength (w_prefix)) = (k + 1 )) ”
  &&  (CharArray.full w (k + 1 ) w_prefix )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (w_prefix_2: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (n - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : ((Zlength (ptrs_2)) = out_size)) (PreH13 : ((Zlength (rows_2)) = out_size)) (PreH14 : (split_scan_state_101 str_l n start rows_2 )) (PreH15 : (w_prefix_2 = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH16 : ((Zlength (w_prefix_2)) = k)) ,
  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ ((app (w_prefix_2) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ ((Zlength ((word_payload_101 (str_l) (start) ((start + (k + 1 ) ))))) = (k + 1 )) ”
  &&  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_8 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (len = (n - start ))) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : ((Zlength (ptrs_2)) = out_size)) (PreH13 : ((Zlength (rows_2)) = out_size)) (PreH14 : (split_scan_state_101 str_l n start rows_2 )) (PreH15 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH16 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (w_full: (@list Z))  (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_full = (word_row_101 (str_l) (start) (n))) ” 
  &&  “ ((Zlength (w_full)) = (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
) \/
(
forall (str_l: (@list Z)) (w: Z) (w_prefix: (@list Z)) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : ((Zlength (ptrs_2)) = out_size)) (PreH14 : ((Zlength (rows_2)) = out_size)) (PreH15 : (split_scan_state_101 str_l n start rows_2 )) (PreH16 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH17 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w (k + 1 ) (app (w_prefix) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  EX (rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ ((Zlength (ptrs_2)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ ((Zlength ((word_row_101 (str_l) (start) (n)))) = (len + 1 )) ”
  &&  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
  **  (words_rows_heap_101 ptrs_2 rows )
).

Definition words_string_entail_wit_9_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs_2)) = out_size)) (PreH15 : ((Zlength (rows_2)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n (-1) rows ) ” 
  &&  “ (problem_101_spec_z str_l rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n (-1) rows ) ” 
  &&  “ (problem_101_spec_z str_l rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_9_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs_2)) = out_size)) (PreH15 : ((Zlength (rows_2)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n (-1) rows ) ” 
  &&  “ (problem_101_spec_z str_l rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z)) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n (-1) rows ) ” 
  &&  “ (problem_101_spec_z str_l rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_entail_wit_9_3 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs_2: (@list Z)) (rows_2: (@list (@list Z))) (w_full: (@list Z)) (n: Z) (out_size: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= n)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : ((Zlength (ptrs_2)) = out_size)) (PreH11 : ((Zlength (rows_2)) = out_size)) (PreH12 : (split_scan_state_101 str_l n start rows_2 )) (PreH13 : (w_full = (word_row_101 (str_l) (start) (n)))) (PreH14 : ((Zlength (w_full)) = (len + 1 ))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs_2 rows_2 )
|--
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (ch: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (rows)) = (out_size + 1 )) ” 
  &&  “ (split_scan_state_101 str_l n (-1) rows ) ” 
  &&  “ (problem_101_spec_z str_l rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
  ||
  (EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (ch_2: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = (out_size + 1 )) ” 
  &&  “ ((Zlength (rows)) = (out_size + 1 )) ” 
  &&  “ (split_scan_state_101 str_l n (-1) rows ) ” 
  &&  “ (problem_101_spec_z str_l rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows ))
.

Definition words_string_return_wit_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (n: Z) (out_size: Z) (start: Z) (ch: Z) (len: Z) (w: Z) (out: Z) (data_2: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH3 : (0 <= out_size)) (PreH4 : (out_size <= (n + 1 ))) (PreH5 : (start = (-1))) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 127)) (PreH8 : (0 <= len)) (PreH9 : (len <= n)) (PreH10 : (w = 0)) (PreH11 : ((Zlength (ptrs)) = out_size)) (PreH12 : ((Zlength (rows)) = out_size)) (PreH13 : (split_scan_state_101 str_l n (-1) rows )) (PreH14 : (problem_101_spec_z str_l rows )) ,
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
forall (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (n: Z) (out_size: Z) (start: Z) (ch: Z) (len: Z) (w: Z) (out: Z) (data_2: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH4 : (0 <= out_size)) (PreH5 : (out_size <= (n + 1 ))) (PreH6 : (start = (-1))) (PreH7 : (0 <= ch)) (PreH8 : (ch <= 127)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (w = 0)) (PreH12 : ((Zlength (ptrs)) = out_size)) (PreH13 : ((Zlength (rows)) = out_size)) (PreH14 : (split_scan_state_101 str_l n (-1) rows )) (PreH15 : (problem_101_spec_z str_l rows )) ,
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

Definition words_string_return_wit_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (n: Z) (out_size: Z) (start: Z) (ch: Z) (len: Z) (w: Z) (out: Z) (data_2: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH3 : (0 <= out_size)) (PreH4 : (out_size <= (n + 1 ))) (PreH5 : (start = (-1))) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 127)) (PreH8 : (0 <= len)) (PreH9 : (len <= n)) (PreH10 : (0 < w)) (PreH11 : ((Zlength (ptrs)) = out_size)) (PreH12 : ((Zlength (rows)) = out_size)) (PreH13 : (split_scan_state_101 str_l n (-1) rows )) (PreH14 : (problem_101_spec_z str_l rows )) ,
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
forall (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (n: Z) (out_size: Z) (start: Z) (ch: Z) (len: Z) (w: Z) (out: Z) (data_2: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH4 : (0 <= out_size)) (PreH5 : (out_size <= (n + 1 ))) (PreH6 : (start = (-1))) (PreH7 : (0 <= ch)) (PreH8 : (ch <= 127)) (PreH9 : (0 <= len)) (PreH10 : (len <= n)) (PreH11 : (0 < w)) (PreH12 : ((Zlength (ptrs)) = out_size)) (PreH13 : ((Zlength (rows)) = out_size)) (PreH14 : (split_scan_state_101 str_l n (-1) rows )) (PreH15 : (problem_101_spec_z str_l rows )) ,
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
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= (n + 1 ))) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= n)) (PreH27 : (w = 0)) (PreH28 : ((Zlength (ptrs)) = out_size)) (PreH29 : ((Zlength (rows)) = out_size)) (PreH30 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_4_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= (n + 1 ))) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= n)) (PreH27 : (w = 0)) (PreH28 : ((Zlength (ptrs)) = out_size)) (PreH29 : ((Zlength (rows)) = out_size)) (PreH30 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_4_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (w = 0)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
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
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= (n + 1 ))) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= n)) (PreH27 : (0 < w)) (PreH28 : ((Zlength (ptrs)) = out_size)) (PreH29 : ((Zlength (rows)) = out_size)) (PreH30 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_5_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= (n + 1 ))) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len <= n)) (PreH27 : (0 < w)) (PreH28 : ((Zlength (ptrs)) = out_size)) (PreH29 : ((Zlength (rows)) = out_size)) (PreH30 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_5_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= (n + 1 ))) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= len)) (PreH13 : (len <= n)) (PreH14 : (0 < w)) (PreH15 : ((Zlength (ptrs)) = out_size)) (PreH16 : ((Zlength (rows)) = out_size)) (PreH17 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_5 := words_string_partial_solve_wit_5_pure -> words_string_partial_solve_wit_5_aux.

Definition words_string_partial_solve_wit_6_pure := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= (n + 1 ))) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= len)) (PreH27 : (len <= n)) (PreH28 : (0 < w)) (PreH29 : ((Zlength (ptrs)) = out_size)) (PreH30 : ((Zlength (rows)) = out_size)) (PreH31 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_6_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= (n + 1 ))) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= len)) (PreH27 : (len <= n)) (PreH28 : (0 < w)) (PreH29 : ((Zlength (ptrs)) = out_size)) (PreH30 : ((Zlength (rows)) = out_size)) (PreH31 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_6_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (0 < w)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_6 := words_string_partial_solve_wit_6_pure -> words_string_partial_solve_wit_6_aux.

Definition words_string_partial_solve_wit_7_pure := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= (n + 1 ))) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= len)) (PreH27 : (len <= n)) (PreH28 : (w = 0)) (PreH29 : ((Zlength (ptrs)) = out_size)) (PreH30 : ((Zlength (rows)) = out_size)) (PreH31 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_7_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= (n + 1 ))) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= len)) (PreH27 : (len <= n)) (PreH28 : (w = 0)) (PreH29 : ((Zlength (ptrs)) = out_size)) (PreH30 : ((Zlength (rows)) = out_size)) (PreH31 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_7_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len <= n)) (PreH15 : (w = 0)) (PreH16 : ((Zlength (ptrs)) = out_size)) (PreH17 : ((Zlength (rows)) = out_size)) (PreH18 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_7 := words_string_partial_solve_wit_7_pure -> words_string_partial_solve_wit_7_aux.

Definition words_string_partial_solve_wit_8 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (i - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) (PreH16 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH17 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + k )))) ” 
  &&  “ ((Zlength (w_prefix)) = k) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  (CharArray.full w k w_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_9 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (n: Z) (start: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (i - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : ((Zlength (ptrs)) = out_size)) (PreH14 : ((Zlength (rows)) = out_size)) (PreH15 : (split_scan_state_101 str_l i start rows )) (PreH16 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH17 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + k )))) ” 
  &&  “ ((Zlength (w_prefix)) = k) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  (CharArray.full w k w_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_10 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (i: Z) (n: Z) (out_size: Z) (ch: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= n)) (PreH7 : (0 <= ch)) (PreH8 : (ch <= 127)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : ((Zlength (ptrs)) = out_size)) (PreH13 : ((Zlength (rows)) = out_size)) (PreH14 : (split_scan_state_101 str_l i start rows )) (PreH15 : (w_full = (word_row_101 (str_l) (start) (i)))) (PreH16 : ((Zlength (w_full)) = (len + 1 ))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ” 
  &&  “ (w_full = (word_row_101 (str_l) (start) (i))) ” 
  &&  “ ((Zlength (w_full)) = (len + 1 )) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_11_pure := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (start >= INT_MIN)) (PreH7 : ((n - start ) >= INT_MIN)) (PreH8 : (ch >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 < w)) (PreH25 : ((Zlength (ptrs)) = out_size)) (PreH26 : ((Zlength (rows)) = out_size)) (PreH27 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_11_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (start >= INT_MIN)) (PreH7 : ((n - start ) >= INT_MIN)) (PreH8 : (ch >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 < w)) (PreH25 : ((Zlength (ptrs)) = out_size)) (PreH26 : ((Zlength (rows)) = out_size)) (PreH27 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_11_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 < w)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 < w) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_11 := words_string_partial_solve_wit_11_pure -> words_string_partial_solve_wit_11_aux.

Definition words_string_partial_solve_wit_12_pure := 
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (start >= INT_MIN)) (PreH7 : ((n - start ) >= INT_MIN)) (PreH8 : (ch >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (w = 0)) (PreH25 : ((Zlength (ptrs)) = out_size)) (PreH26 : ((Zlength (rows)) = out_size)) (PreH27 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_12_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (start >= INT_MIN)) (PreH7 : ((n - start ) >= INT_MIN)) (PreH8 : (ch >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= (n + 1 ))) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (w = 0)) (PreH25 : ((Zlength (ptrs)) = out_size)) (PreH26 : ((Zlength (rows)) = out_size)) (PreH27 : (split_scan_state_101 str_l i start rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_12_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (start: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (w: Z) (len: Z) (ch: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (ptrs)) = out_size)) (PreH15 : ((Zlength (rows)) = out_size)) (PreH16 : (split_scan_state_101 str_l i start rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l i start rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_12 := words_string_partial_solve_wit_12_pure -> words_string_partial_solve_wit_12_aux.

Definition words_string_partial_solve_wit_13 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (n - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : ((Zlength (ptrs)) = out_size)) (PreH12 : ((Zlength (rows)) = out_size)) (PreH13 : (split_scan_state_101 str_l n start rows )) (PreH14 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH15 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + k )))) ” 
  &&  “ ((Zlength (w_prefix)) = k) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  (CharArray.full w k w_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_14 := 
forall (s_pre: Z) (str_l: (@list Z)) (data: Z) (out: Z) (w: Z) (w_prefix: (@list Z)) (rows: (@list (@list Z))) (ptrs: (@list Z)) (out_size: Z) (start: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (len = (n - start ))) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (n + 1 ))) (PreH11 : ((Zlength (ptrs)) = out_size)) (PreH12 : ((Zlength (rows)) = out_size)) (PreH13 : (split_scan_state_101 str_l n start rows )) (PreH14 : (w_prefix = (word_payload_101 (str_l) (start) ((start + k ))))) (PreH15 : ((Zlength (w_prefix)) = k)) ,
  (CharArray.full w k w_prefix )
  **  (CharArray.undef_seg w k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_prefix = (word_payload_101 (str_l) (start) ((start + k )))) ” 
  &&  “ ((Zlength (w_prefix)) = k) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  (CharArray.full w k w_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 ptrs rows )
.

Definition words_string_partial_solve_wit_15 := 
forall (s_pre: Z) (str_l: (@list Z)) (ptrs: (@list Z)) (rows: (@list (@list Z))) (w_full: (@list Z)) (n: Z) (out_size: Z) (start: Z) (len: Z) (out: Z) (data: Z) (w: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH3 : (0 <= out_size)) (PreH4 : (out_size <= n)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (len = (n - start ))) (PreH8 : ((Zlength (ptrs)) = out_size)) (PreH9 : ((Zlength (rows)) = out_size)) (PreH10 : (split_scan_state_101 str_l n start rows )) (PreH11 : (w_full = (word_row_101 (str_l) (start) (n)))) (PreH12 : ((Zlength (w_full)) = (len + 1 ))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ ((Zlength (ptrs)) = out_size) ” 
  &&  “ ((Zlength (rows)) = out_size) ” 
  &&  “ (split_scan_state_101 str_l n start rows ) ” 
  &&  “ (w_full = (word_row_101 (str_l) (start) (n))) ” 
  &&  “ ((Zlength (w_full)) = (len + 1 )) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (CharArray.full w (len + 1 ) w_full )
  **  (words_rows_heap_101 ptrs rows )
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
Axiom proof_of_words_string_safety_wit_46 : words_string_safety_wit_46.
Axiom proof_of_words_string_safety_wit_47 : words_string_safety_wit_47.
Axiom proof_of_words_string_safety_wit_48 : words_string_safety_wit_48.
Axiom proof_of_words_string_safety_wit_49 : words_string_safety_wit_49.
Axiom proof_of_words_string_safety_wit_50 : words_string_safety_wit_50.
Axiom proof_of_words_string_safety_wit_51 : words_string_safety_wit_51.
Axiom proof_of_words_string_safety_wit_52 : words_string_safety_wit_52.
Axiom proof_of_words_string_safety_wit_53 : words_string_safety_wit_53.
Axiom proof_of_words_string_safety_wit_54 : words_string_safety_wit_54.
Axiom proof_of_words_string_safety_wit_55 : words_string_safety_wit_55.
Axiom proof_of_words_string_safety_wit_56 : words_string_safety_wit_56.
Axiom proof_of_words_string_safety_wit_57 : words_string_safety_wit_57.
Axiom proof_of_words_string_safety_wit_58 : words_string_safety_wit_58.
Axiom proof_of_words_string_safety_wit_59 : words_string_safety_wit_59.
Axiom proof_of_words_string_safety_wit_60 : words_string_safety_wit_60.
Axiom proof_of_words_string_safety_wit_61 : words_string_safety_wit_61.
Axiom proof_of_words_string_safety_wit_62 : words_string_safety_wit_62.
Axiom proof_of_words_string_safety_wit_63 : words_string_safety_wit_63.
Axiom proof_of_words_string_safety_wit_64 : words_string_safety_wit_64.
Axiom proof_of_words_string_safety_wit_65 : words_string_safety_wit_65.
Axiom proof_of_words_string_safety_wit_66 : words_string_safety_wit_66.
Axiom proof_of_words_string_safety_wit_67 : words_string_safety_wit_67.
Axiom proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Axiom proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Axiom proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Axiom proof_of_words_string_entail_wit_2_3 : words_string_entail_wit_2_3.
Axiom proof_of_words_string_entail_wit_2_4 : words_string_entail_wit_2_4.
Axiom proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Axiom proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Axiom proof_of_words_string_entail_wit_5_1 : words_string_entail_wit_5_1.
Axiom proof_of_words_string_entail_wit_5_2 : words_string_entail_wit_5_2.
Axiom proof_of_words_string_entail_wit_5_3 : words_string_entail_wit_5_3.
Axiom proof_of_words_string_entail_wit_5_4 : words_string_entail_wit_5_4.
Axiom proof_of_words_string_entail_wit_5_5 : words_string_entail_wit_5_5.
Axiom proof_of_words_string_entail_wit_5_6 : words_string_entail_wit_5_6.
Axiom proof_of_words_string_entail_wit_5_7 : words_string_entail_wit_5_7.
Axiom proof_of_words_string_entail_wit_5_8 : words_string_entail_wit_5_8.
Axiom proof_of_words_string_entail_wit_5_9 : words_string_entail_wit_5_9.
Axiom proof_of_words_string_entail_wit_6_1 : words_string_entail_wit_6_1.
Axiom proof_of_words_string_entail_wit_6_2 : words_string_entail_wit_6_2.
Axiom proof_of_words_string_entail_wit_7 : words_string_entail_wit_7.
Axiom proof_of_words_string_entail_wit_8 : words_string_entail_wit_8.
Axiom proof_of_words_string_entail_wit_9_1 : words_string_entail_wit_9_1.
Axiom proof_of_words_string_entail_wit_9_2 : words_string_entail_wit_9_2.
Axiom proof_of_words_string_entail_wit_9_3 : words_string_entail_wit_9_3.
Axiom proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Axiom proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Axiom proof_of_words_string_partial_solve_wit_1_pure : words_string_partial_solve_wit_1_pure.
Axiom proof_of_words_string_partial_solve_wit_1 : words_string_partial_solve_wit_1.
Axiom proof_of_words_string_partial_solve_wit_2 : words_string_partial_solve_wit_2.
Axiom proof_of_words_string_partial_solve_wit_3_pure : words_string_partial_solve_wit_3_pure.
Axiom proof_of_words_string_partial_solve_wit_3 : words_string_partial_solve_wit_3.
Axiom proof_of_words_string_partial_solve_wit_4_pure : words_string_partial_solve_wit_4_pure.
Axiom proof_of_words_string_partial_solve_wit_4 : words_string_partial_solve_wit_4.
Axiom proof_of_words_string_partial_solve_wit_5_pure : words_string_partial_solve_wit_5_pure.
Axiom proof_of_words_string_partial_solve_wit_5 : words_string_partial_solve_wit_5.
Axiom proof_of_words_string_partial_solve_wit_6_pure : words_string_partial_solve_wit_6_pure.
Axiom proof_of_words_string_partial_solve_wit_6 : words_string_partial_solve_wit_6.
Axiom proof_of_words_string_partial_solve_wit_7_pure : words_string_partial_solve_wit_7_pure.
Axiom proof_of_words_string_partial_solve_wit_7 : words_string_partial_solve_wit_7.
Axiom proof_of_words_string_partial_solve_wit_8 : words_string_partial_solve_wit_8.
Axiom proof_of_words_string_partial_solve_wit_9 : words_string_partial_solve_wit_9.
Axiom proof_of_words_string_partial_solve_wit_10 : words_string_partial_solve_wit_10.
Axiom proof_of_words_string_partial_solve_wit_11_pure : words_string_partial_solve_wit_11_pure.
Axiom proof_of_words_string_partial_solve_wit_11 : words_string_partial_solve_wit_11.
Axiom proof_of_words_string_partial_solve_wit_12_pure : words_string_partial_solve_wit_12_pure.
Axiom proof_of_words_string_partial_solve_wit_12 : words_string_partial_solve_wit_12.
Axiom proof_of_words_string_partial_solve_wit_13 : words_string_partial_solve_wit_13.
Axiom proof_of_words_string_partial_solve_wit_14 : words_string_partial_solve_wit_14.
Axiom proof_of_words_string_partial_solve_wit_15 : words_string_partial_solve_wit_15.

End VC_Correct.
