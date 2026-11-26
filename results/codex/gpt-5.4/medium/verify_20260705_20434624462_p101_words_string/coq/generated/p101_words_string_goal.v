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
Require Import SimpleC.EE.CAV.verify_20260705_20434624462_p101_words_string.deps.p101_words_string.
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
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-1) <= start)) (PreH10 : (start < i)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (w = 0)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (problem_101_pre_z str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition words_string_safety_wit_12 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-1) <= start)) (PreH10 : (start < i)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= last_idx)) (PreH18 : (last_idx < out_size)) (PreH19 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition words_string_safety_wit_13 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition words_string_safety_wit_14 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition words_string_safety_wit_15 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_16 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_17 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_18 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_19 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_20 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_21 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_22 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_23 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_24 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_25 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_26 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_27 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_28 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_29 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_30 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_31 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= last_idx)) (PreH22 : (last_idx < out_size)) (PreH23 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH24 : (out_size = (Zlength (output_rows)))) (PreH25 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_words_input_101 str_l )) (PreH28 : (problem_101_pre_z str_l )) (PreH29 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_32 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (w = 0)) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_33 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (w = 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_34 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= last_idx)) (PreH23 : (last_idx < out_size)) (PreH24 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH25 : (out_size = (Zlength (output_rows)))) (PreH26 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH27 : (all_ascii str_l )) (PreH28 : (valid_words_input_101 str_l )) (PreH29 : (problem_101_pre_z str_l )) (PreH30 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_35 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_36 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_37 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_38 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_39 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_40 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_41 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_42 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_43 := 
(
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition words_string_safety_wit_43_split_goal_1 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition words_string_safety_wit_43_split_goal_2 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_44 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_45 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_46 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_47 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_48 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_49 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_50 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_51 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_52 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-1) <= start)) (PreH10 : (start < i)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (w = 0)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (problem_101_pre_z str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_53 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-1) <= start)) (PreH10 : (start < i)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= len)) (PreH16 : (len <= n)) (PreH17 : (0 <= last_idx)) (PreH18 : (last_idx < out_size)) (PreH19 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_54 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition words_string_safety_wit_55 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition words_string_safety_wit_56 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition words_string_safety_wit_57 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_58 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition words_string_safety_wit_59 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_60 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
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
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_61 := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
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
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_62 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_63 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_64 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_65 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_66 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_67 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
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
  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < 0) ” 
  &&  “ (0 = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_2_1 := 
(
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (0 <= last_idx)) (PreH22 : (last_idx < out_size)) (PreH23 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_words_input_101 str_l )) (PreH28 : (problem_101_pre_z str_l )) (PreH29 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH7 : (i < n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((-1) <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (0 <= last_idx)) (PreH24 : (last_idx < out_size)) (PreH25 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH28 : (all_ascii str_l )) (PreH29 : (valid_words_input_101 str_l )) (PreH30 : (problem_101_pre_z str_l )) (PreH31 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_2_2 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= start)) (PreH14 : (start < i)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= i)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= len)) (PreH20 : (len <= n)) (PreH21 : (w = 0)) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH7 : (i < n)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (0 <= n)) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((-1) <= start)) (PreH16 : (start < i)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= i)) (PreH19 : (0 <= ch)) (PreH20 : (ch <= 127)) (PreH21 : (0 <= len)) (PreH22 : (len <= n)) (PreH23 : (w = 0)) (PreH24 : (out_size = (Zlength (output_rows_2)))) (PreH25 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_words_input_101 str_l )) (PreH28 : (problem_101_pre_z str_l )) (PreH29 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_2_3 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (w = 0)) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((-1) <= start)) (PreH17 : (start < i)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (w = 0)) (PreH25 : (out_size = (Zlength (output_rows_2)))) (PreH26 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH27 : (all_ascii str_l )) (PreH28 : (valid_words_input_101 str_l )) (PreH29 : (problem_101_pre_z str_l )) (PreH30 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_2_4 := 
(
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= last_idx)) (PreH23 : (last_idx < out_size)) (PreH24 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH25 : (out_size = (Zlength (output_rows_2)))) (PreH26 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH27 : (all_ascii str_l )) (PreH28 : (valid_words_input_101 str_l )) (PreH29 : (problem_101_pre_z str_l )) (PreH30 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (0 <= n)) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((-1) <= start)) (PreH17 : (start < i)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= i)) (PreH20 : (0 <= ch)) (PreH21 : (ch <= 127)) (PreH22 : (0 <= len)) (PreH23 : (len <= n)) (PreH24 : (0 <= last_idx)) (PreH25 : (last_idx < out_size)) (PreH26 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH29 : (all_ascii str_l )) (PreH30 : (valid_words_input_101 str_l )) (PreH31 : (problem_101_pre_z str_l )) (PreH32 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_3 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_4 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= start)) (PreH11 : (start < i)) (PreH12 : (len = (i - start ))) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= k)) (PreH16 : (k <= len)) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (problem_101_pre_z str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
).

Definition words_string_entail_wit_5_1 := 
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < i)) (PreH11 : (len = (i - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (ch: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < (i + 1 )) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z)  (ch_2: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < (i + 1 )) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < (out_size + 1 )) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_2 := 
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx_2: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx_2)) (PreH20 : (last_idx_2 < out_size)) (PreH21 : (w = (Znth (last_idx_2) (output_ptrs_2) (0)))) (PreH22 : (out_size = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_3 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_4 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_5 := 
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx_2: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx_2)) (PreH21 : (last_idx_2 < out_size)) (PreH22 : (w = (Znth (last_idx_2) (output_ptrs_2) (0)))) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_6 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_7 := 
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx_2: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx_2)) (PreH21 : (last_idx_2 < out_size)) (PreH22 : (w = (Znth (last_idx_2) (output_ptrs_2) (0)))) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_8 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_5_9 := 
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx_2: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx_2)) (PreH21 : (last_idx_2 < out_size)) (PreH22 : (w = (Znth (last_idx_2) (output_ptrs_2) (0)))) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (last_idx: Z) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_6_1 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (ch >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : (i >= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (w = 0)) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_6_2 := 
(
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH23 : (out_size = (Zlength (output_rows_2)))) (PreH24 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (retval: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (ch >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (start >= 0)) (PreH6 : (i >= n)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((-1) <= start)) (PreH15 : (start < i)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (0 <= len)) (PreH21 : (len <= n)) (PreH22 : (0 <= last_idx)) (PreH23 : (last_idx < out_size)) (PreH24 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH25 : (out_size = (Zlength (output_rows_2)))) (PreH26 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH27 : (all_ascii str_l )) (PreH28 : (valid_words_input_101 str_l )) (PreH29 : (problem_101_pre_z str_l )) (PreH30 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_7 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_8 := 
(
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (0 <= k)) (PreH15 : (k <= len)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (problem_101_pre_z str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (w <> 0)) (PreH10 : (0 <= start)) (PreH11 : (start < n)) (PreH12 : (len = (n - start ))) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (0 <= k)) (PreH16 : (k <= len)) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (problem_101_pre_z str_l )) (PreH22 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
).

Definition words_string_entail_wit_9_1 := 
forall (str_l: (@list Z)) (s: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs_2) (0)))) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (out_idx: Z)  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= out_idx) ” 
  &&  “ (out_idx < (Zlength (output_ptrs))) ” 
  &&  “ (w = (Znth (out_idx) (output_ptrs) (0))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_9_2 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (out_idx: Z)  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= out_idx) ” 
  &&  “ (out_idx < (Zlength (output_ptrs))) ” 
  &&  “ (w = (Znth (out_idx) (output_ptrs) (0))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_entail_wit_9_3 := 
forall (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (w <> 0)) (PreH9 : (0 <= start)) (PreH10 : (start < n)) (PreH11 : (len = (n - start ))) (PreH12 : (0 <= out_size)) (PreH13 : (out_size < (n + 1 ))) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (problem_101_pre_z str_l )) (PreH19 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
|--
  (EX (output_ptrs: (@list Z))  (out_idx: Z)  (ch: Z)  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= out_idx) ” 
  &&  “ (out_idx < (Zlength (output_ptrs))) ” 
  &&  “ (w = (Znth (out_idx) (output_ptrs) (0))) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (ch_2: Z)  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (0 <= ch_2) ” 
  &&  “ (ch_2 <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows)))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows ))
.

Definition words_string_return_wit_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_idx: Z) (out: Z) (data_2: Z) (n: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (w: Z) (s: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : ((-1) <= start)) (PreH5 : (start <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size = (Zlength (output_rows_2)))) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (0 <= out_idx)) (PreH13 : (out_idx < (Zlength (output_ptrs_2)))) (PreH14 : (w = (Znth (out_idx) (output_ptrs_2) (0)))) (PreH15 : ((Zlength (output_rows_2)) <= ((string_length (str_l)) + 1 ))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : (problem_101_spec_z str_l output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows_2)))
  **  (store_string s str_l )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) ((string_length (str_l)) + 1 ) )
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
forall (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_idx: Z) (out: Z) (data_2: Z) (n: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (w: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((-1) <= start)) (PreH6 : (start <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size = (Zlength (output_rows_2)))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (0 <= out_idx)) (PreH14 : (out_idx < (Zlength (output_ptrs_2)))) (PreH15 : (w = (Znth (out_idx) (output_ptrs_2) (0)))) (PreH16 : ((Zlength (output_rows_2)) <= ((string_length (str_l)) + 1 ))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (problem_101_spec_z str_l output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((Zlength (output_rows_2)) = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
).

Definition words_string_return_wit_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data_2: Z) (n: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (w: Z) (s: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : ((-1) <= start)) (PreH5 : (start <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size = (Zlength (output_rows_2)))) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= len)) (PreH11 : (len <= n)) (PreH12 : (w = 0)) (PreH13 : ((Zlength (output_rows_2)) <= ((string_length (str_l)) + 1 ))) (PreH14 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH15 : (problem_101_spec_z str_l output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_rows_2)))
  **  (store_string s str_l )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) ((string_length (str_l)) + 1 ) )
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
forall (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data_2: Z) (n: Z) (start: Z) (out_size: Z) (ch: Z) (len: Z) (w: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : ((-1) <= start)) (PreH6 : (start <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size = (Zlength (output_rows_2)))) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= len)) (PreH12 : (len <= n)) (PreH13 : (w = 0)) (PreH14 : ((Zlength (output_rows_2)) <= ((string_length (str_l)) + 1 ))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (problem_101_spec_z str_l output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) ((string_length (str_l)) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((Zlength (output_rows_2)) = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_101_spec_z str_l output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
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
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_4_aux := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (0 <= last_idx)) (PreH20 : (last_idx < out_size)) (PreH21 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH22 : (out_size = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH24 : (all_ascii str_l )) (PreH25 : (valid_words_input_101 str_l )) (PreH26 : (problem_101_pre_z str_l )) (PreH27 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_4 := words_string_partial_solve_wit_4_pure -> words_string_partial_solve_wit_4_aux.

Definition words_string_partial_solve_wit_5_pure := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_5_aux := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 2 ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((-1) <= start)) (PreH12 : (start < i)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= i)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= len)) (PreH18 : (len <= n)) (PreH19 : (w = 0)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (problem_101_pre_z str_l )) (PreH25 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_5 := words_string_partial_solve_wit_5_pure -> words_string_partial_solve_wit_5_aux.

Definition words_string_partial_solve_wit_6_pure := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_6_aux := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (w = 0)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_6 := words_string_partial_solve_wit_6_pure -> words_string_partial_solve_wit_6_aux.

Definition words_string_partial_solve_wit_7_pure := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_7_aux := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 2 ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((-1) <= start)) (PreH13 : (start < i)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= i)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= len)) (PreH19 : (len <= n)) (PreH20 : (0 <= last_idx)) (PreH21 : (last_idx < out_size)) (PreH22 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (all_ascii str_l )) (PreH26 : (valid_words_input_101 str_l )) (PreH27 : (problem_101_pre_z str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_7 := words_string_partial_solve_wit_7_pure -> words_string_partial_solve_wit_7_aux.

Definition words_string_partial_solve_wit_8 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_9 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (i: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= i)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_10 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (i: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : ((n + 2 ) < INT_MAX)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (w <> 0)) (PreH7 : (0 <= start)) (PreH8 : (start < i)) (PreH9 : (len = (i - start ))) (PreH10 : (0 <= out_size)) (PreH11 : (out_size < (n + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (all_ascii str_l )) (PreH15 : (valid_words_input_101 str_l )) (PreH16 : (problem_101_pre_z str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (i)) )
.

Definition words_string_partial_solve_wit_11_pure := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_11_aux := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (w = 0)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (problem_101_pre_z str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (w = 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_11 := words_string_partial_solve_wit_11_pure -> words_string_partial_solve_wit_11_aux.

Definition words_string_partial_solve_wit_12_pure := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ”
.

Definition words_string_partial_solve_wit_12_aux := 
forall (str_l: (@list Z)) (s: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (w: Z) (last_idx: Z) (len: Z) (ch: Z) (out_size: Z) (start: Z) (i: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= n)) (PreH5 : ((n + 2 ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((-1) <= start)) (PreH11 : (start < i)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= i)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= len)) (PreH17 : (len <= n)) (PreH18 : (0 <= last_idx)) (PreH19 : (last_idx < out_size)) (PreH20 : (w = (Znth (last_idx) (output_ptrs) (0)))) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : (all_ascii str_l )) (PreH24 : (valid_words_input_101 str_l )) (PreH25 : (problem_101_pre_z str_l )) (PreH26 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((-1) <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= n) ” 
  &&  “ (0 <= last_idx) ” 
  &&  “ (last_idx < out_size) ” 
  &&  “ (w = (Znth (last_idx) (output_ptrs) (0))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_12 := words_string_partial_solve_wit_12_pure -> words_string_partial_solve_wit_12_aux.

Definition words_string_partial_solve_wit_13 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k < len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_14 := 
forall (str_l: (@list Z)) (s: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (k: Z) (out_size: Z) (len: Z) (start: Z) (w: Z) (data: Z) (out: Z) (n: Z) (PreH1 : (k >= len)) (PreH2 : (n = (string_length (str_l)))) (PreH3 : (0 <= n)) (PreH4 : ((n + 2 ) < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (w <> 0)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= len)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (problem_101_pre_z str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_15 := 
forall (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (n: Z) (out: Z) (data: Z) (w: Z) (start: Z) (len: Z) (out_size: Z) (s: Z) (PreH1 : (n = (string_length (str_l)))) (PreH2 : (0 <= n)) (PreH3 : ((n + 2 ) < INT_MAX)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (w <> 0)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : (0 <= out_size)) (PreH11 : (out_size < (n + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (all_ascii str_l )) (PreH15 : (valid_words_input_101 str_l )) (PreH16 : (problem_101_pre_z str_l )) (PreH17 : (split_scan_state_101 str_l n start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (problem_101_pre_z str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (len + 1 ) (word_row_101 (str_l) (start) (n)) )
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
