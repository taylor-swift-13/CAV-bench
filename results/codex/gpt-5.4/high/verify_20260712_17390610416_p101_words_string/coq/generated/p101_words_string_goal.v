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
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (out <> 0)) (PreH17 : (out_data_v <> 0)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (0 <= out_size)) (PreH21 : (out_size <= i)) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition words_string_safety_wit_12 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (out <> 0)) (PreH17 : (out_data_v <> 0)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (0 <= out_size)) (PreH21 : (out_size <= i)) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition words_string_safety_wit_13 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w <> 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition words_string_safety_wit_14 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w = 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition words_string_safety_wit_15 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w <> 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_16 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w = 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_17 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_18 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_19 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_20 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_21 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_22 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_23 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition words_string_safety_wit_24 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_25 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition words_string_safety_wit_26 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_27 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : ((len + 1 ) > 0)) (PreH21 : ((len + 1 ) < INT_MAX)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_28 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : ((len + 1 ) > 0)) (PreH21 : ((len + 1 ) < INT_MAX)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_29 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (i - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= i)) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_30 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= len)) (PreH18 : (len < INT_MAX)) (PreH19 : (0 <= start)) (PreH20 : (start < i)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_31 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (i - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= i)) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_32 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 32)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_33 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 44)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_34 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 32)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_35 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 32)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_36 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 44)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_37 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 44)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_38 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_39 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_40 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 32)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_41 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 44)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_42 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_43 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_44 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_45 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_46 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_47 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_48 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_49 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_50 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (out <> 0)) (PreH17 : (out_data_v <> 0)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (0 <= out_size)) (PreH21 : (out_size <= i)) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_51 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (out <> 0)) (PreH17 : (out_data_v <> 0)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (0 <= out_size)) (PreH21 : (out_size <= i)) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_52 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w = 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition words_string_safety_wit_53 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w <> 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition words_string_safety_wit_54 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w = 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition words_string_safety_wit_55 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w = 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_56 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w <> 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition words_string_safety_wit_57 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w <> 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_58 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_59 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_60 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (len = (n - start ))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= n)) (PreH25 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_61 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < n)) (PreH19 : (w <> 0)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_62 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (len = (n - start ))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= n)) (PreH25 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_63 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < n)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= n)) (PreH27 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_64 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < n)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= n)) (PreH27 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_65 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < n)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= n)) (PreH27 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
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
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) output_rows ) ”
  &&  (store_string s_pre str_l )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.seg retval_3 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg retval_3 (Zlength (output_ptrs)) (retval + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) output_rows ) ”
  &&  (store_string s_pre str_l )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.seg retval_3 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg retval_3 (Zlength (output_ptrs)) (retval + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_2_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  (“ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (s_2: Z)  (start_2: Z)  (output_ptrs_2: (@list Z))  (output_rows_2: (@list (@list Z)))  (out_size_2: Z)  (out_data_v_2: Z)  (out_2: Z)  (w_2: Z)  (len_2: Z)  (ch_2: Z)  (n_2: Z)  (i_2: Z) ,
  “ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (EX (s_2: Z)  (start_2: Z)  (output_ptrs_2: (@list Z))  (output_rows_2: (@list (@list Z)))  (out_size_2: Z)  (out_data_v_2: Z)  (out_2: Z)  (w_2: Z)  (len_2: Z)  (ch_2: Z)  (n_2: Z)  (i_2: Z) ,
  “ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (“ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_2_2 := 
forall (str_l: (@list Z)) (s_2: Z) (start_2: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size_2: Z) (out_data_v_2: Z) (out_2: Z) (w_2: Z) (len_2: Z) (ch_2: Z) (n_2: Z) (i_2: Z) (PreH1 : (start_2 >= 0)) (PreH2 : ((Znth i_2 (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i_2 (c_string (str_l)) 0) <> 32)) (PreH4 : (i_2 < n_2)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_2)) (PreH7 : (n_2 = (string_length (str_l)))) (PreH8 : (0 <= n_2)) (PreH9 : (n_2 < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch_2)) (PreH15 : (ch_2 <= 127)) (PreH16 : (0 <= len_2)) (PreH17 : (len_2 < INT_MAX)) (PreH18 : (w_2 = 0)) (PreH19 : (out_2 <> 0)) (PreH20 : (out_data_v_2 <> 0)) (PreH21 : (out_size_2 = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size_2)) (PreH24 : (out_size_2 <= i_2)) (PreH25 : (split_scan_state_101 str_l i_2 start_2 output_rows_2 )) ,
  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  (store_string s_2 str_l )
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (s: Z)  (start: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (out_size: Z)  (out_data_v: Z)  (out: Z)  (w: Z)  (len: Z)  (ch: Z)  (n: Z)  (i: Z) ,
  “ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (“ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (“ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (EX (s: Z)  (start: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (out_size: Z)  (out_data_v: Z)  (out: Z)  (w: Z)  (len: Z)  (ch: Z)  (n: Z)  (i: Z) ,
  “ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_2_3 := 
forall (str_l: (@list Z)) (s_2: Z) (start_2: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size_2: Z) (out_data_v_2: Z) (out_2: Z) (w_2: Z) (len_2: Z) (ch_2: Z) (n_2: Z) (i_2: Z) (PreH1 : (start_2 >= 0)) (PreH2 : ((Znth i_2 (c_string (str_l)) 0) = 32)) (PreH3 : (i_2 < n_2)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_2)) (PreH6 : (n_2 = (string_length (str_l)))) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch_2)) (PreH14 : (ch_2 <= 127)) (PreH15 : (0 <= len_2)) (PreH16 : (len_2 < INT_MAX)) (PreH17 : (w_2 = 0)) (PreH18 : (out_2 <> 0)) (PreH19 : (out_data_v_2 <> 0)) (PreH20 : (out_size_2 = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : (0 <= out_size_2)) (PreH23 : (out_size_2 <= i_2)) (PreH24 : (split_scan_state_101 str_l i_2 start_2 output_rows_2 )) ,
  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  (store_string s_2 str_l )
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (s: Z)  (start: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (out_size: Z)  (out_data_v: Z)  (out: Z)  (w: Z)  (len: Z)  (ch: Z)  (n: Z)  (i: Z) ,
  “ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (“ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (“ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (EX (s: Z)  (start: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (out_size: Z)  (out_data_v: Z)  (out: Z)  (w: Z)  (len: Z)  (ch: Z)  (n: Z)  (i: Z) ,
  “ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_2_4 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  (“ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (s_2: Z)  (start_2: Z)  (output_ptrs_2: (@list Z))  (output_rows_2: (@list (@list Z)))  (out_size_2: Z)  (out_data_v_2: Z)  (out_2: Z)  (w_2: Z)  (len_2: Z)  (ch_2: Z)  (n_2: Z)  (i_2: Z) ,
  “ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (EX (s_2: Z)  (start_2: Z)  (output_ptrs_2: (@list Z))  (output_rows_2: (@list (@list Z)))  (out_size_2: Z)  (out_data_v_2: Z)  (out_2: Z)  (w_2: Z)  (len_2: Z)  (ch_2: Z)  (n_2: Z)  (i_2: Z) ,
  “ (0 <= (i_2 - start_2 )) ” 
  &&  “ (((i_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (i_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (i_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ ((Znth i_2 (c_string (str_l)) 0) = 32) ” 
  &&  “ (i_2 < n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i_2 (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
  ||
  (“ (0 <= (i - start )) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_3_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= (i - start ))) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (start <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (0 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len < INT_MAX)) (PreH30 : (w <> 0)) (PreH31 : (out <> 0)) (PreH32 : (out_data_v <> 0)) (PreH33 : (out_size = (Zlength (output_rows_2)))) (PreH34 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH35 : (0 <= out_size)) (PreH36 : (out_size <= i)) (PreH37 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_3_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= (i - start ))) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (start <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (0 <= n)) (PreH21 : (n < INT_MAX)) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= len)) (PreH29 : (len < INT_MAX)) (PreH30 : (w = 0)) (PreH31 : (out <> 0)) (PreH32 : (out_data_v <> 0)) (PreH33 : (out_size = (Zlength (output_rows_2)))) (PreH34 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH35 : (0 <= out_size)) (PreH36 : (out_size <= i)) (PreH37 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_3_3 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= (i - start ))) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (start <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (0 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH27 : (0 <= ch)) (PreH28 : (ch <= 127)) (PreH29 : (0 <= len)) (PreH30 : (len < INT_MAX)) (PreH31 : (w = 0)) (PreH32 : (out <> 0)) (PreH33 : (out_data_v <> 0)) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH36 : (0 <= out_size)) (PreH37 : (out_size <= i)) (PreH38 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_3_4 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= (i - start ))) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (start <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (0 <= n)) (PreH22 : (n < INT_MAX)) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH27 : (0 <= ch)) (PreH28 : (ch <= 127)) (PreH29 : (0 <= len)) (PreH30 : (len < INT_MAX)) (PreH31 : (w <> 0)) (PreH32 : (out <> 0)) (PreH33 : (out_data_v <> 0)) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH36 : (0 <= out_size)) (PreH37 : (out_size <= i)) (PreH38 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_4_1 := 
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : ((len + 1 ) > 0)) (PreH21 : ((len + 1 ) < INT_MAX)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : ((len + 1 ) > 0)) (PreH21 : ((len + 1 ) < INT_MAX)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_entail_wit_4_2 := 
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : ((len + 1 ) > 0)) (PreH21 : ((len + 1 ) < INT_MAX)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : ((len + 1 ) > 0)) (PreH21 : ((len + 1 ) < INT_MAX)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_entail_wit_5 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= len)) (PreH18 : (len < INT_MAX)) (PreH19 : (0 <= start)) (PreH20 : (start < i)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= len)) (PreH18 : (len < INT_MAX)) (PreH19 : (0 <= start)) (PreH20 : (start < i)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_entail_wit_6 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (len = (i - start ))) (PreH17 : (0 <= len)) (PreH18 : (len < INT_MAX)) (PreH19 : (0 <= start)) (PreH20 : (start < i)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (ch = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch = 32) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (ch = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch = 44) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) ))
.

Definition words_string_entail_wit_7_1 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 32)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_2 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH13 : (ch = 44)) (PreH14 : (len = (i - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < i)) (PreH19 : ((len + 1 ) > 0)) (PreH20 : ((len + 1 ) < INT_MAX)) (PreH21 : (w <> 0)) (PreH22 : (out <> 0)) (PreH23 : (out_data_v <> 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= i)) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_3 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_4 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_5 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_6 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_7 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_8 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_9 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w = 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_7_10 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (all_ascii str_l )) (PreH11 : (valid_words_input_101 str_l )) (PreH12 : (problem_101_pre_z str_l )) (PreH13 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= i)) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_8_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w <> 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  (“ (0 <= (n - start )) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (ch <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (ch >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (s_2: Z)  (start_2: Z)  (output_ptrs_2: (@list Z))  (output_rows_2: (@list (@list Z)))  (out_size_2: Z)  (out_data_v_2: Z)  (out_2: Z)  (w_2: Z)  (len_2: Z)  (ch_2: Z)  (n_2: Z)  (i_2: Z) ,
  “ (0 <= (n_2 - start_2 )) ” 
  &&  “ (((n_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ (ch_2 <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ (ch_2 >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ (i_2 >= n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (n_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> ch_2)
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
.

Definition words_string_entail_wit_8_2 := 
forall (str_l: (@list Z)) (s_2: Z) (start_2: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size_2: Z) (out_data_v_2: Z) (out_2: Z) (w_2: Z) (len_2: Z) (ch_2: Z) (n_2: Z) (i_2: Z) (PreH1 : (start_2 >= 0)) (PreH2 : (i_2 >= n_2)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 <= n_2)) (PreH5 : (n_2 = (string_length (str_l)))) (PreH6 : (0 <= n_2)) (PreH7 : (n_2 < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch_2)) (PreH13 : (ch_2 <= 127)) (PreH14 : (0 <= len_2)) (PreH15 : (len_2 < INT_MAX)) (PreH16 : (w_2 = 0)) (PreH17 : (out_2 <> 0)) (PreH18 : (out_data_v_2 <> 0)) (PreH19 : (out_size_2 = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (0 <= out_size_2)) (PreH22 : (out_size_2 <= i_2)) (PreH23 : (split_scan_state_101 str_l i_2 start_2 output_rows_2 )) ,
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> ch_2)
  **  ((( &( "len" ) )) # Int  |-> (n_2 - start_2 ))
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  (store_string s_2 str_l )
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (s: Z)  (start: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (out_size: Z)  (out_data_v: Z)  (out: Z)  (w: Z)  (len: Z)  (ch: Z)  (n: Z)  (i: Z) ,
  “ (0 <= (n - start )) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (ch <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (ch >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (“ (0 <= (n_2 - start_2 )) ” 
  &&  “ (((n_2 - start_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (start_2 <= INT_MAX) ” 
  &&  “ (out_size_2 <= INT_MAX) ” 
  &&  “ (ch_2 <= INT_MAX) ” 
  &&  “ (n_2 <= INT_MAX) ” 
  &&  “ (start_2 >= INT_MIN) ” 
  &&  “ (out_size_2 >= INT_MIN) ” 
  &&  “ (ch_2 >= INT_MIN) ” 
  &&  “ (n_2 >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start_2 >= 0) ” 
  &&  “ (i_2 >= n_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_2) ” 
  &&  “ (n_2 = (string_length (str_l))) ” 
  &&  “ (0 <= n_2) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len_2) ” 
  &&  “ (len_2 < INT_MAX) ” 
  &&  “ (w_2 = 0) ” 
  &&  “ (out_2 <> 0) ” 
  &&  “ (out_data_v_2 <> 0) ” 
  &&  “ (out_size_2 = (Zlength (output_rows_2))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i_2) ” 
  &&  “ (split_scan_state_101 str_l i_2 start_2 output_rows_2 ) ”
  &&  ((( &( "len" ) )) # Int  |-> (n_2 - start_2 ))
  **  (CharArray.full s_2 ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "ch" ) )) # Int  |-> ch_2)
  **  ((( &( "w" ) )) # Ptr  |-> w_2)
  **  ((( &( "out" ) )) # Ptr  |-> out_2)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v_2)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_2)
  **  ((( &( "start" ) )) # Int  |-> start_2)
  **  ((( &( "s" ) )) # Ptr  |-> s_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v_2)
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (PtrArray.seg out_data_v_2 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v_2 (Zlength (output_ptrs_2)) (n_2 + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 ))
.

Definition words_string_entail_wit_9_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= (n - start ))) (PreH2 : (((n - start ) + 1 ) < INT_MAX)) (PreH3 : (start <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (ch <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : (out_size >= INT_MIN)) (PreH9 : (ch >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (0 <= n)) (PreH18 : (n < INT_MAX)) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (problem_101_pre_z str_l )) (PreH22 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len < INT_MAX)) (PreH27 : (w = 0)) (PreH28 : (out <> 0)) (PreH29 : (out_data_v <> 0)) (PreH30 : (out_size = (Zlength (output_rows_2)))) (PreH31 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= i)) (PreH34 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ ((n - start ) < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ ((n - start ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_9_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= (n - start ))) (PreH2 : (((n - start ) + 1 ) < INT_MAX)) (PreH3 : (start <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (ch <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : (out_size >= INT_MIN)) (PreH9 : (ch >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (n = (string_length (str_l)))) (PreH17 : (0 <= n)) (PreH18 : (n < INT_MAX)) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (problem_101_pre_z str_l )) (PreH22 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH23 : (0 <= ch)) (PreH24 : (ch <= 127)) (PreH25 : (0 <= len)) (PreH26 : (len < INT_MAX)) (PreH27 : (w <> 0)) (PreH28 : (out <> 0)) (PreH29 : (out_data_v <> 0)) (PreH30 : (out_size = (Zlength (output_rows_2)))) (PreH31 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= i)) (PreH34 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ ((n - start ) < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ ((n - start ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_10_1 := 
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_entail_wit_10_2 := 
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_entail_wit_11 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < n)) (PreH19 : (w <> 0)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < n)) (PreH19 : (w <> 0)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_return_wit_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < n)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= n)) (PreH27 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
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
forall (s_pre: Z) (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (n - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < n)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= n)) (PreH27 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (PtrArray.seg out_data_v 0 ((Zlength (output_ptrs_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_return_wit_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w = 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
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
forall (s_pre: Z) (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w = 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_return_wit_3 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (w <> 0)) (PreH17 : (out <> 0)) (PreH18 : (out_data_v <> 0)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (0 <= out_size)) (PreH22 : (out_size <= i)) (PreH23 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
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
forall (s_pre: Z) (str_l: (@list Z)) (s: Z) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (len: Z) (ch: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (w <> 0)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= i)) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs_2)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg out_data_v 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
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
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_4_aux := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w = 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_4 := words_string_partial_solve_wit_4_pure -> words_string_partial_solve_wit_4_aux.

Definition words_string_partial_solve_wit_5_pure := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_5_aux := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (w <> 0)) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((len + 1 ) > 0)) (PreH19 : ((len + 1 ) < INT_MAX)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_5 := words_string_partial_solve_wit_5_pure -> words_string_partial_solve_wit_5_aux.

Definition words_string_partial_solve_wit_6 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (i - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= i)) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition words_string_partial_solve_wit_7 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (i: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (all_ascii str_l )) (PreH10 : (valid_words_input_101 str_l )) (PreH11 : (problem_101_pre_z str_l )) (PreH12 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (len = (i - start ))) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) (PreH18 : (0 <= start)) (PreH19 : (start < i)) (PreH20 : (w <> 0)) (PreH21 : (out <> 0)) (PreH22 : (out_data_v <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= i)) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition words_string_partial_solve_wit_8 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH11 : (ch = 32)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((len + 1 ) > 0)) (PreH18 : ((len + 1 ) < INT_MAX)) (PreH19 : (w <> 0)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (ch = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch = 32) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((out_data_v + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
.

Definition words_string_partial_solve_wit_9 := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (problem_101_pre_z str_l )) (PreH9 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH10 : (ch = (Znth (i) ((c_string (str_l))) (0)))) (PreH11 : (ch = 44)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= len)) (PreH14 : (len < INT_MAX)) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((len + 1 ) > 0)) (PreH18 : ((len + 1 ) < INT_MAX)) (PreH19 : (w <> 0)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= i)) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (ch = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch = 44) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((out_data_v + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
.

Definition words_string_partial_solve_wit_10_pure := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w = 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_10_aux := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w = 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w = 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_10 := words_string_partial_solve_wit_10_pure -> words_string_partial_solve_wit_10_aux.

Definition words_string_partial_solve_wit_11_pure := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w <> 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> out_data_v)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_11_aux := 
forall (str_l: (@list Z)) (out_data_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (ch: Z) (len: Z) (start: Z) (w: Z) (out: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (all_ascii str_l )) (PreH5 : (valid_words_input_101 str_l )) (PreH6 : (problem_101_pre_z str_l )) (PreH7 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (w <> 0)) (PreH14 : (0 <= start)) (PreH15 : (start < n)) (PreH16 : ((len + 1 ) > 0)) (PreH17 : ((len + 1 ) < INT_MAX)) (PreH18 : (out <> 0)) (PreH19 : (out_data_v <> 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (0 <= out_size)) (PreH23 : (out_size <= n)) (PreH24 : (split_scan_state_101 str_l n start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_11 := words_string_partial_solve_wit_11_pure -> words_string_partial_solve_wit_11_aux.

Definition words_string_partial_solve_wit_12 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (len = (n - start ))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= n)) (PreH25 : (split_scan_state_101 str_l n start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition words_string_partial_solve_wit_13 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (all_ascii str_l )) (PreH8 : (valid_words_input_101 str_l )) (PreH9 : (problem_101_pre_z str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (len = (n - start ))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : (0 <= start)) (PreH17 : (start < n)) (PreH18 : (w <> 0)) (PreH19 : (out <> 0)) (PreH20 : (out_data_v <> 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= n)) (PreH25 : (split_scan_state_101 str_l n start output_rows )) ,
  (store_string s str_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition words_string_partial_solve_wit_14 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (out_data_v: Z) (out: Z) (w: Z) (start: Z) (ch: Z) (n: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_words_input_101 str_l )) (PreH10 : (problem_101_pre_z str_l )) (PreH11 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (len = (n - start ))) (PreH15 : (0 <= len)) (PreH16 : (len < INT_MAX)) (PreH17 : (0 <= start)) (PreH18 : (start < n)) (PreH19 : (w <> 0)) (PreH20 : (out <> 0)) (PreH21 : (out_data_v <> 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= n)) (PreH26 : (split_scan_state_101 str_l n start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (PtrArray.undef_seg out_data_v (Zlength (output_ptrs)) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (((string_length (str_l)) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_v <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((out_data_v + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i out_data_v out_size (Zlength (output_ptrs)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg out_data_v 0 (Zlength (output_ptrs)) output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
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
Axiom proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Axiom proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Axiom proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Axiom proof_of_words_string_entail_wit_2_3 : words_string_entail_wit_2_3.
Axiom proof_of_words_string_entail_wit_2_4 : words_string_entail_wit_2_4.
Axiom proof_of_words_string_entail_wit_3_1 : words_string_entail_wit_3_1.
Axiom proof_of_words_string_entail_wit_3_2 : words_string_entail_wit_3_2.
Axiom proof_of_words_string_entail_wit_3_3 : words_string_entail_wit_3_3.
Axiom proof_of_words_string_entail_wit_3_4 : words_string_entail_wit_3_4.
Axiom proof_of_words_string_entail_wit_4_1 : words_string_entail_wit_4_1.
Axiom proof_of_words_string_entail_wit_4_2 : words_string_entail_wit_4_2.
Axiom proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Axiom proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
Axiom proof_of_words_string_entail_wit_7_1 : words_string_entail_wit_7_1.
Axiom proof_of_words_string_entail_wit_7_2 : words_string_entail_wit_7_2.
Axiom proof_of_words_string_entail_wit_7_3 : words_string_entail_wit_7_3.
Axiom proof_of_words_string_entail_wit_7_4 : words_string_entail_wit_7_4.
Axiom proof_of_words_string_entail_wit_7_5 : words_string_entail_wit_7_5.
Axiom proof_of_words_string_entail_wit_7_6 : words_string_entail_wit_7_6.
Axiom proof_of_words_string_entail_wit_7_7 : words_string_entail_wit_7_7.
Axiom proof_of_words_string_entail_wit_7_8 : words_string_entail_wit_7_8.
Axiom proof_of_words_string_entail_wit_7_9 : words_string_entail_wit_7_9.
Axiom proof_of_words_string_entail_wit_7_10 : words_string_entail_wit_7_10.
Axiom proof_of_words_string_entail_wit_8_1 : words_string_entail_wit_8_1.
Axiom proof_of_words_string_entail_wit_8_2 : words_string_entail_wit_8_2.
Axiom proof_of_words_string_entail_wit_9_1 : words_string_entail_wit_9_1.
Axiom proof_of_words_string_entail_wit_9_2 : words_string_entail_wit_9_2.
Axiom proof_of_words_string_entail_wit_10_1 : words_string_entail_wit_10_1.
Axiom proof_of_words_string_entail_wit_10_2 : words_string_entail_wit_10_2.
Axiom proof_of_words_string_entail_wit_11 : words_string_entail_wit_11.
Axiom proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Axiom proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Axiom proof_of_words_string_return_wit_3 : words_string_return_wit_3.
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
Axiom proof_of_words_string_partial_solve_wit_8 : words_string_partial_solve_wit_8.
Axiom proof_of_words_string_partial_solve_wit_9 : words_string_partial_solve_wit_9.
Axiom proof_of_words_string_partial_solve_wit_10_pure : words_string_partial_solve_wit_10_pure.
Axiom proof_of_words_string_partial_solve_wit_10 : words_string_partial_solve_wit_10.
Axiom proof_of_words_string_partial_solve_wit_11_pure : words_string_partial_solve_wit_11_pure.
Axiom proof_of_words_string_partial_solve_wit_11 : words_string_partial_solve_wit_11.
Axiom proof_of_words_string_partial_solve_wit_12 : words_string_partial_solve_wit_12.
Axiom proof_of_words_string_partial_solve_wit_13 : words_string_partial_solve_wit_13.
Axiom proof_of_words_string_partial_solve_wit_14 : words_string_partial_solve_wit_14.

End VC_Correct.
