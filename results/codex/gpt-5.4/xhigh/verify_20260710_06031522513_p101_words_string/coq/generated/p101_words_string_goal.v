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
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= out_size)) (PreH5 : (out_size <= i)) (PreH6 : (out_size < (n + 1 ))) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (out_size = (Zlength (output_rows)))) (PreH12 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH13 : (valid_string str_l )) (PreH14 : (all_ascii str_l )) (PreH15 : (valid_words_input_101 str_l )) (PreH16 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition words_string_safety_wit_12 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (44 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 44) ”
.

Definition words_string_safety_wit_13 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_14 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_15 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_16 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition words_string_safety_wit_17 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_18 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_19 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition words_string_safety_wit_20 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_21 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_22 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size < (n + 1 ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : (valid_string str_l )) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_23 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 44)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_24 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 32)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_25 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (i - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH17 : (ch0 = 44)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (valid_string str_l )) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_26 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (i - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH17 : (ch0 = 32)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (valid_string str_l )) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_27 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 44)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_28 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 32)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_29 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_30 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_31 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_32 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_33 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_34 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_35 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_36 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition words_string_safety_wit_36_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition words_string_safety_wit_36_split_goal_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_37 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition words_string_safety_wit_37_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition words_string_safety_wit_37_split_goal_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_38 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_39 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_40 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_41 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition words_string_safety_wit_42 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= out_size)) (PreH5 : (out_size <= i)) (PreH6 : (out_size < (n + 1 ))) (PreH7 : (n = (string_length (str_l)))) (PreH8 : ((n + 2 ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (out_size = (Zlength (output_rows)))) (PreH12 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH13 : (valid_string str_l )) (PreH14 : (all_ascii str_l )) (PreH15 : (valid_words_input_101 str_l )) (PreH16 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_43 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (len0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition words_string_safety_wit_44 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition words_string_safety_wit_45 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition words_string_safety_wit_46 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_47 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= n)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (n - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition words_string_safety_wit_48 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (n - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : (valid_string str_l )) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition words_string_safety_wit_49 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= n)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (n - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition words_string_safety_wit_50 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= n)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (n - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition words_string_safety_wit_51 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= n)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (n - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition words_string_safety_wit_52 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= n)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (n - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l n start output_rows )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs output_rows )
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
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < (retval + 1 )) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (valid_string str_l )) (PreH6 : (all_ascii str_l )) (PreH7 : (valid_words_input_101 str_l )) (PreH8 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH9 : (problem_101_pre_z str_l )) ,
  TT && emp 
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < (retval + 1 )) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ ((retval + 2 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength ((@nil Z))) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l 0 (-1) output_rows ) ”
  &&  (words_rows_heap_101 (@nil Z) output_rows )
).

Definition words_string_entail_wit_2_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) ))
.

Definition words_string_entail_wit_2_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH5 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= i)) (PreH11 : (out_size < (n + 1 ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (valid_string str_l )) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) ))
.

Definition words_string_entail_wit_3_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (i - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH17 : (ch0 = 44)) (PreH18 : (out_size = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH20 : (valid_string str_l )) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) ))
.

Definition words_string_entail_wit_3_2 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (i - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH17 : (ch0 = 32)) (PreH18 : (out_size = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH20 : (valid_string str_l )) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) ))
.

Definition words_string_entail_wit_4_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 44)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (w) ((@nil Z))))))) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  (words_rows_heap_101 (app (output_ptrs_2) ((cons (w) ((@nil Z))))) output_rows )
).

Definition words_string_entail_wit_4_2 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (i - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (w <> 0)) (PreH17 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH18 : (ch0 = 32)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : (valid_string str_l )) (PreH22 : (all_ascii str_l )) (PreH23 : (valid_words_input_101 str_l )) (PreH24 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (w) ((@nil Z))))))) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) (-1) output_rows ) ”
  &&  (words_rows_heap_101 (app (output_ptrs_2) ((cons (w) ((@nil Z))))) output_rows )
).

Definition words_string_entail_wit_4_3 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_4_4 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH4 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_4_5 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH4 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) i output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_4_6 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 44)) (PreH4 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l (i + 1 ) start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_5 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full retval 0 (word_payload_101 (str_l) (start) ((start + 0 ))) )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((word_payload_101 (str_l) (start) ((start + 0 ))) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_entail_wit_6 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (n - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (valid_string str_l )) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (word_payload_101 (str_l) (start) ((start + (k + 1 ) ))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (n - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : (valid_string str_l )) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (word_payload_101 (str_l) (start) ((start + (k + 1 ) )))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (words_rows_heap_101 output_ptrs_2 output_rows )
).

Definition words_string_return_wit_1 := 
(
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (data_2: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= n)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (n - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data_2 <> 0)) (PreH16 : (w <> 0)) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (PtrArray.seg data_2 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data_2 (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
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
forall (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (w: Z) (data_2: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= n)) (PreH10 : (out_size < (n + 1 ))) (PreH11 : (len = (n - start ))) (PreH12 : (n = (string_length (str_l)))) (PreH13 : ((n + 2 ) < INT_MAX)) (PreH14 : (out <> 0)) (PreH15 : (data_2 <> 0)) (PreH16 : (w <> 0)) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l n start output_rows_2 )) ,
  (PtrArray.seg data_2 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_seg data_2 (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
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
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data_2: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data_2 <> 0)) (PreH12 : (out_size = (Zlength (output_rows_2)))) (PreH13 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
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
forall (str_l: (@list Z)) (start: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (data_2: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data_2 <> 0)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows_2 )) ,
  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs_2 output_rows_2 )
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
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= i)) (PreH21 : (out_size < (n + 1 ))) (PreH22 : (n = (string_length (str_l)))) (PreH23 : ((n + 2 ) < INT_MAX)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH28 : (valid_string str_l )) (PreH29 : (all_ascii str_l )) (PreH30 : (valid_words_input_101 str_l )) (PreH31 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_4_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= i)) (PreH21 : (out_size < (n + 1 ))) (PreH22 : (n = (string_length (str_l)))) (PreH23 : ((n + 2 ) < INT_MAX)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH28 : (valid_string str_l )) (PreH29 : (all_ascii str_l )) (PreH30 : (valid_words_input_101 str_l )) (PreH31 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_4_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (n = (string_length (str_l)))) (PreH10 : ((n + 2 ) < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : (valid_string str_l )) (PreH16 : (all_ascii str_l )) (PreH17 : (valid_words_input_101 str_l )) (PreH18 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_4 := words_string_partial_solve_wit_4_pure -> words_string_partial_solve_wit_4_aux.

Definition words_string_partial_solve_wit_5_pure := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size <= i)) (PreH22 : (out_size < (n + 1 ))) (PreH23 : (n = (string_length (str_l)))) (PreH24 : ((n + 2 ) < INT_MAX)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH29 : (valid_string str_l )) (PreH30 : (all_ascii str_l )) (PreH31 : (valid_words_input_101 str_l )) (PreH32 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_5_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((i - start ) <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (start >= INT_MIN)) (PreH8 : ((i - start ) >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start >= 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH16 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH17 : (i < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= out_size)) (PreH21 : (out_size <= i)) (PreH22 : (out_size < (n + 1 ))) (PreH23 : (n = (string_length (str_l)))) (PreH24 : ((n + 2 ) < INT_MAX)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH29 : (valid_string str_l )) (PreH30 : (all_ascii str_l )) (PreH31 : (valid_words_input_101 str_l )) (PreH32 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_5_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 44)) (PreH3 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : (valid_string str_l )) (PreH17 : (all_ascii str_l )) (PreH18 : (valid_words_input_101 str_l )) (PreH19 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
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
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_5 := words_string_partial_solve_wit_5_pure -> words_string_partial_solve_wit_5_aux.

Definition words_string_partial_solve_wit_6 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 44)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_7 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 32)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_8 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 44)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_9 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < i)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= i)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (i - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH16 : (ch0 = 32)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : (valid_string str_l )) (PreH20 : (all_ascii str_l )) (PreH21 : (valid_words_input_101 str_l )) (PreH22 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_10 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (i - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH17 : (ch0 = 44)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (valid_string str_l )) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 44) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_11 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch0: Z) (w: Z) (data: Z) (out: Z) (n: Z) (out_size: Z) (i: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < i)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (i - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (ch0 = (Znth (i) ((c_string (str_l))) (0)))) (PreH17 : (ch0 = 32)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : (valid_string str_l )) (PreH21 : (all_ascii str_l )) (PreH22 : (valid_words_input_101 str_l )) (PreH23 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (ch0 = (Znth (i) ((c_string (str_l))) (0))) ” 
  &&  “ (ch0 = 32) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_12_pure := 
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ”
) \/
(
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch0 <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (start >= INT_MIN)) (PreH7 : ((n - start ) >= INT_MIN)) (PreH8 : (ch0 >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (out_size < (n + 1 ))) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((n + 2 ) < INT_MAX)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (valid_string str_l )) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_words_input_101 str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
).

Definition words_string_partial_solve_wit_12_pure_split_goal_1 := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w0: Z) (ch0: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : ((n - start ) <= INT_MAX)) (PreH3 : (ch0 <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (start >= INT_MIN)) (PreH7 : ((n - start ) >= INT_MIN)) (PreH8 : (ch0 >= INT_MIN)) (PreH9 : (out_size >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (0 <= ((string_length (str_l)) + 1 ))) (PreH12 : (start >= 0)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= i)) (PreH18 : (out_size < (n + 1 ))) (PreH19 : (n = (string_length (str_l)))) (PreH20 : ((n + 2 ) < INT_MAX)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (out_size = (Zlength (output_rows)))) (PreH24 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH25 : (valid_string str_l )) (PreH26 : (all_ascii str_l )) (PreH27 : (valid_words_input_101 str_l )) (PreH28 : (split_scan_state_101 str_l i start output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch0)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "w" ) )) # Ptr  |-> w0)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
.

Definition words_string_partial_solve_wit_12_aux := 
forall (s_pre: Z) (str_l: (@list Z)) (start: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (data: Z) (out: Z) (out_size: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= out_size)) (PreH6 : (out_size <= i)) (PreH7 : (out_size < (n + 1 ))) (PreH8 : (n = (string_length (str_l)))) (PreH9 : ((n + 2 ) < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH14 : (valid_string str_l )) (PreH15 : (all_ascii str_l )) (PreH16 : (valid_words_input_101 str_l )) (PreH17 : (split_scan_state_101 str_l i start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l i start output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
.

Definition words_string_partial_solve_wit_12 := words_string_partial_solve_wit_12_pure -> words_string_partial_solve_wit_12_aux.

Definition words_string_partial_solve_wit_13 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= n)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (n - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_14 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (0 <= out_size)) (PreH7 : (out_size <= n)) (PreH8 : (out_size < (n + 1 ))) (PreH9 : (len = (n - start ))) (PreH10 : (n = (string_length (str_l)))) (PreH11 : ((n + 2 ) < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (w <> 0)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : (valid_string str_l )) (PreH18 : (all_ascii str_l )) (PreH19 : (valid_words_input_101 str_l )) (PreH20 : (split_scan_state_101 str_l n start output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
  **  (CharArray.full w k (word_payload_101 (str_l) (start) ((start + k ))) )
.

Definition words_string_partial_solve_wit_15 := 
forall (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (w: Z) (data: Z) (out: Z) (out_size: Z) (n: Z) (start: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= start)) (PreH6 : (start < n)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= n)) (PreH9 : (out_size < (n + 1 ))) (PreH10 : (len = (n - start ))) (PreH11 : (n = (string_length (str_l)))) (PreH12 : ((n + 2 ) < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (w <> 0)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : (valid_string str_l )) (PreH19 : (all_ascii str_l )) (PreH20 : (valid_words_input_101 str_l )) (PreH21 : (split_scan_state_101 str_l n start output_rows )) ,
  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size (n + 1 ) )
  **  (words_rows_heap_101 output_ptrs output_rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ ((n + 2 ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (w <> 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (valid_string str_l ) ” 
  &&  “ (all_ascii str_l ) ” 
  &&  “ (valid_words_input_101 str_l ) ” 
  &&  “ (split_scan_state_101 str_l n start output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((word_payload_101 (str_l) (start) ((start + k )))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 out_size output_ptrs )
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
Axiom proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Axiom proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Axiom proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Axiom proof_of_words_string_entail_wit_3_1 : words_string_entail_wit_3_1.
Axiom proof_of_words_string_entail_wit_3_2 : words_string_entail_wit_3_2.
Axiom proof_of_words_string_entail_wit_4_1 : words_string_entail_wit_4_1.
Axiom proof_of_words_string_entail_wit_4_2 : words_string_entail_wit_4_2.
Axiom proof_of_words_string_entail_wit_4_3 : words_string_entail_wit_4_3.
Axiom proof_of_words_string_entail_wit_4_4 : words_string_entail_wit_4_4.
Axiom proof_of_words_string_entail_wit_4_5 : words_string_entail_wit_4_5.
Axiom proof_of_words_string_entail_wit_4_6 : words_string_entail_wit_4_6.
Axiom proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Axiom proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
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
Axiom proof_of_words_string_partial_solve_wit_6 : words_string_partial_solve_wit_6.
Axiom proof_of_words_string_partial_solve_wit_7 : words_string_partial_solve_wit_7.
Axiom proof_of_words_string_partial_solve_wit_8 : words_string_partial_solve_wit_8.
Axiom proof_of_words_string_partial_solve_wit_9 : words_string_partial_solve_wit_9.
Axiom proof_of_words_string_partial_solve_wit_10 : words_string_partial_solve_wit_10.
Axiom proof_of_words_string_partial_solve_wit_11 : words_string_partial_solve_wit_11.
Axiom proof_of_words_string_partial_solve_wit_12_pure : words_string_partial_solve_wit_12_pure.
Axiom proof_of_words_string_partial_solve_wit_12 : words_string_partial_solve_wit_12.
Axiom proof_of_words_string_partial_solve_wit_13 : words_string_partial_solve_wit_13.
Axiom proof_of_words_string_partial_solve_wit_14 : words_string_partial_solve_wit_14.
Axiom proof_of_words_string_partial_solve_wit_15 : words_string_partial_solve_wit_15.

End VC_Correct.
