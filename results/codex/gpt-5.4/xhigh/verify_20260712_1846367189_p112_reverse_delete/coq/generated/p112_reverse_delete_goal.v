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
Require Import p112_reverse_delete.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function reverse_delete -----*)

Definition reverse_delete_safety_wit_1 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_2 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "pal" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reverse_delete_safety_wit_3 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_4 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "hit" ) )) # Ptr  |->_)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_5 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "filtered" ) )) # Ptr  |->_)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition reverse_delete_safety_wit_6 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "filtered" ) )) # Ptr  |->_)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reverse_delete_safety_wit_7 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (s_l)))) (PreH4 : (0 <= ((string_length (c_l)) + 1 ))) (PreH5 : (0 <= ((string_length (s_l)) + 1 ))) (PreH6 : (valid_string s_l )) (PreH7 : (valid_string c_l )) (PreH8 : (valid_reverse_delete_input_112 s_l c_l )) (PreH9 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH10 : ((string_length (c_l)) < INT_MAX)) (PreH11 : (problem_112_pre_z s_l c_l )) ,
  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "filtered" ) )) # Ptr  |-> retval_2)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition reverse_delete_safety_wit_8 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (s_l)))) (PreH4 : (0 <= ((string_length (c_l)) + 1 ))) (PreH5 : (0 <= ((string_length (s_l)) + 1 ))) (PreH6 : (valid_string s_l )) (PreH7 : (valid_string c_l )) (PreH8 : (valid_reverse_delete_input_112 s_l c_l )) (PreH9 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH10 : ((string_length (c_l)) < INT_MAX)) (PreH11 : (problem_112_pre_z s_l c_l )) ,
  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "filtered" ) )) # Ptr  |-> retval_2)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition reverse_delete_safety_wit_9 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_4)
  **  (PtrArray.undef_full retval_4 2 )
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_4)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "filtered" ) )) # Ptr  |-> retval_2)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_10 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (strchr_result c_l ch retval c_pre )) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH17 : ((Zlength (filtered_prefix)) = k)) (PreH18 : (ch = (Znth (i) (s_l) (0)))) (PreH19 : (97 <= ch)) (PreH20 : (ch <= 122)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) ,
  (store_string c_pre c_l )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "hit" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_11 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH18 : ((Zlength (filtered_prefix)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (app (filtered_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "hit" ) )) # Ptr  |-> retval)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition reverse_delete_safety_wit_12 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH18 : ((Zlength (filtered_prefix)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (app (filtered_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "hit" ) )) # Ptr  |-> retval)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition reverse_delete_safety_wit_13 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH18 : ((Zlength (filtered_prefix)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (store_string c_pre c_l )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "hit" ) )) # Ptr  |-> retval)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition reverse_delete_safety_wit_14 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (filtered_prefix: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string s_l )) (PreH3 : (valid_string c_l )) (PreH4 : (valid_reverse_delete_input_112 s_l c_l )) (PreH5 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH6 : ((string_length (c_l)) < INT_MAX)) (PreH7 : (problem_112_pre_z s_l c_l )) (PreH8 : (n = (string_length (s_l)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (pal = 1)) (PreH14 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH15 : ((Zlength (filtered_prefix)) = k)) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_15 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (filtered_prefix: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i >= n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH17 : ((Zlength (filtered_prefix)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full filtered (k + 1 ) (app (filtered_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_16 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (pal: Z) (filtered_prefix: (@list Z)) (i: Z) (k: Z) (n: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (k ÷ 2 ))) (PreH12 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH13 : ((Zlength (filtered_prefix)) = k)) (PreH14 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ ((k <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition reverse_delete_safety_wit_17 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (pal: Z) (filtered_prefix: (@list Z)) (i: Z) (k: Z) (n: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= i)) (PreH11 : (i <= (k ÷ 2 ))) (PreH12 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH13 : ((Zlength (filtered_prefix)) = k)) (PreH14 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition reverse_delete_safety_wit_18 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (valid_string s_l )) (PreH4 : (valid_string c_l )) (PreH5 : (valid_reverse_delete_input_112 s_l c_l )) (PreH6 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH7 : ((string_length (c_l)) < INT_MAX)) (PreH8 : (problem_112_pre_z s_l c_l )) (PreH9 : (n = (string_length (s_l)))) (PreH10 : (1 <= k)) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < (k ÷ 2 ))) (PreH15 : (0 <= i)) (PreH16 : (i < (k + 1 ))) (PreH17 : (0 <= ((k - 1 ) - i ))) (PreH18 : (((k - 1 ) - i ) < (k + 1 ))) (PreH19 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH20 : ((Zlength (filtered_prefix)) = k)) (PreH21 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (((k - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k - 1 ) - i )) ”
.

Definition reverse_delete_safety_wit_19 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (valid_string s_l )) (PreH4 : (valid_string c_l )) (PreH5 : (valid_reverse_delete_input_112 s_l c_l )) (PreH6 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH7 : ((string_length (c_l)) < INT_MAX)) (PreH8 : (problem_112_pre_z s_l c_l )) (PreH9 : (n = (string_length (s_l)))) (PreH10 : (1 <= k)) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < (k ÷ 2 ))) (PreH15 : (0 <= i)) (PreH16 : (i < (k + 1 ))) (PreH17 : (0 <= ((k - 1 ) - i ))) (PreH18 : (((k - 1 ) - i ) < (k + 1 ))) (PreH19 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH20 : ((Zlength (filtered_prefix)) = k)) (PreH21 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ ((k - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition reverse_delete_safety_wit_20 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (valid_string s_l )) (PreH4 : (valid_string c_l )) (PreH5 : (valid_reverse_delete_input_112 s_l c_l )) (PreH6 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH7 : ((string_length (c_l)) < INT_MAX)) (PreH8 : (problem_112_pre_z s_l c_l )) (PreH9 : (n = (string_length (s_l)))) (PreH10 : (1 <= k)) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < (k ÷ 2 ))) (PreH15 : (0 <= i)) (PreH16 : (i < (k + 1 ))) (PreH17 : (0 <= ((k - 1 ) - i ))) (PreH18 : (((k - 1 ) - i ) < (k + 1 ))) (PreH19 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH20 : ((Zlength (filtered_prefix)) = k)) (PreH21 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reverse_delete_safety_wit_21 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : ((Znth i (c_string (filtered_prefix)) 0) <> (Znth ((k - 1 ) - i ) (c_string (filtered_prefix)) 0))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (1 <= k)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (0 <= i)) (PreH15 : (i < (k ÷ 2 ))) (PreH16 : (0 <= i)) (PreH17 : (i < (k + 1 ))) (PreH18 : (0 <= ((k - 1 ) - i ))) (PreH19 : (((k - 1 ) - i ) < (k + 1 ))) (PreH20 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH21 : ((Zlength (filtered_prefix)) = k)) (PreH22 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_22 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : ((Znth i (c_string (filtered_prefix)) 0) = (Znth ((k - 1 ) - i ) (c_string (filtered_prefix)) 0))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (1 <= k)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (0 <= i)) (PreH15 : (i < (k ÷ 2 ))) (PreH16 : (0 <= i)) (PreH17 : (i < (k + 1 ))) (PreH18 : (0 <= ((k - 1 ) - i ))) (PreH19 : (((k - 1 ) - i ) < (k + 1 ))) (PreH20 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH21 : ((Zlength (filtered_prefix)) = k)) (PreH22 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition reverse_delete_safety_wit_23 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH11 : ((Zlength (filtered_prefix)) = k)) (PreH12 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_24 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= (k + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH14 : ((Zlength (filtered_prefix)) = k)) (PreH15 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) ,
  ((( &( "truth" ) )) # Ptr  |->_)
  **  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_delete_safety_wit_25 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (truth: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (pal <> 0)) (PreH11 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH12 : ((Zlength (filtered_prefix)) = k)) (PreH13 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH14 : ((pal_bool_112 (filtered_prefix)) = true)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((( &( "truth" ) )) # Ptr  |-> truth)
  **  (CharArray.full truth 5 (bool_row_112 (true)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reverse_delete_safety_wit_26 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (truth: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (pal = 0)) (PreH11 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH12 : ((Zlength (filtered_prefix)) = k)) (PreH13 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH14 : ((pal_bool_112 (filtered_prefix)) = false)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((( &( "truth" ) )) # Ptr  |-> truth)
  **  (CharArray.full truth 6 (bool_row_112 (false)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reverse_delete_entail_wit_1 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  (PtrArray.undef_full retval_4 2 )
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_4)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (retval = (string_length (s_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l 0 filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_4 <> 0) ”
  &&  (CharArray.full retval_2 0 filtered_prefix )
  **  (CharArray.undef_seg retval_2 0 ((string_length (s_l)) + 1 ) )
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_4)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full retval_4 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  (PtrArray.undef_full retval_4 2 )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
|--
  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l 0 (@nil Z) ) ” 
  &&  “ (0 <= retval) ”
  &&  (CharArray.undef_full retval_2 ((string_length (s_l)) + 1 ) )
  **  (PtrArray.undef_full retval_4 2 )
).

Definition reverse_delete_entail_wit_1_split_goal_1 := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  (PtrArray.undef_full retval_4 2 )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition reverse_delete_entail_wit_1_split_goal_2 := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  (PtrArray.undef_full retval_4 2 )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
|--
  “ (filter_prefix_state_112 s_l c_l 0 (@nil Z) ) ”
.

Definition reverse_delete_entail_wit_1_split_goal_3 := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  (PtrArray.undef_full retval_4 2 )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
|--
  “ (0 <= retval) ”
.

Definition reverse_delete_entail_wit_1_split_goal_spatial := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = (string_length (s_l)))) (PreH5 : (0 <= ((string_length (c_l)) + 1 ))) (PreH6 : (0 <= ((string_length (s_l)) + 1 ))) (PreH7 : (valid_string s_l )) (PreH8 : (valid_string c_l )) (PreH9 : (valid_reverse_delete_input_112 s_l c_l )) (PreH10 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH11 : ((string_length (c_l)) < INT_MAX)) (PreH12 : (problem_112_pre_z s_l c_l )) ,
  (PtrArray.undef_full retval_4 2 )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
|--
  (CharArray.undef_full retval_2 ((string_length (s_l)) + 1 ) )
  **  (PtrArray.undef_full retval_4 2 )
.

Definition reverse_delete_entail_wit_2 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (i < n)) (PreH2 : (valid_string s_l )) (PreH3 : (valid_string c_l )) (PreH4 : (valid_reverse_delete_input_112 s_l c_l )) (PreH5 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH6 : ((string_length (c_l)) < INT_MAX)) (PreH7 : (problem_112_pre_z s_l c_l )) (PreH8 : (n = (string_length (s_l)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (pal = 1)) (PreH14 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH15 : ((Zlength (filtered_prefix_2)) = k)) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) ,
  (CharArray.full filtered k filtered_prefix_2 )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (pal = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l i filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ ((Znth i (c_string (s_l)) 0) = (Znth (i) (s_l) (0))) ” 
  &&  “ (97 <= (Znth i (c_string (s_l)) 0)) ” 
  &&  “ ((Znth i (c_string (s_l)) 0) <= 122) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ ((Znth i (c_string (s_l)) 0) <= 122) ” 
  &&  “ (97 <= (Znth i (c_string (s_l)) 0)) ” 
  &&  “ ((Znth i (c_string (s_l)) 0) = (Znth (i) (s_l) (0))) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_2_split_goal_1 := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ ((Znth i (c_string (s_l)) 0) <= 122) ”
.

Definition reverse_delete_entail_wit_2_split_goal_2 := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ (97 <= (Znth i (c_string (s_l)) 0)) ”
.

Definition reverse_delete_entail_wit_2_split_goal_3 := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ ((Znth i (c_string (s_l)) 0) = (Znth (i) (s_l) (0))) ”
.

Definition reverse_delete_entail_wit_2_split_goal_spatial := 
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i < n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_entail_wit_3_1 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (app (filtered_prefix_2) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "hit" ) )) # Ptr  |-> retval)
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ (pal = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l (i + 1 ) filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = (k + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered (k + 1 ) filtered_prefix )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
) \/
(
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ ((Zlength ((app (filtered_prefix_2) ((cons (ch) ((@nil Z))))))) = (k + 1 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l (i + 1 ) (app (filtered_prefix_2) ((cons (ch) ((@nil Z))))) ) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_3_1_split_goal_1 := 
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ ((Zlength ((app (filtered_prefix_2) ((cons (ch) ((@nil Z))))))) = (k + 1 )) ”
.

Definition reverse_delete_entail_wit_3_1_split_goal_2 := 
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ (filter_prefix_state_112 s_l c_l (i + 1 ) (app (filtered_prefix_2) ((cons (ch) ((@nil Z))))) ) ”
.

Definition reverse_delete_entail_wit_3_1_split_goal_spatial := 
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_entail_wit_3_2 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (store_string c_pre c_l )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (CharArray.full filtered k filtered_prefix_2 )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  ((( &( "hit" ) )) # Ptr  |-> retval)
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ (pal = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l (i + 1 ) filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "hit" ) )) # Ptr  |->_)
) \/
(
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ (filter_prefix_state_112 s_l c_l (i + 1 ) filtered_prefix_2 ) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_3_2_split_goal_1 := 
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  “ (filter_prefix_state_112 s_l c_l (i + 1 ) filtered_prefix_2 ) ”
.

Definition reverse_delete_entail_wit_3_2_split_goal_spatial := 
forall (c_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH18 : ((Zlength (filtered_prefix_2)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_entail_wit_4 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i >= n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (app (filtered_prefix_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (k ÷ 2 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix 0 pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (filtered_prefix_2: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i >= n)) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (pal = 1)) (PreH16 : (filter_prefix_state_112 s_l c_l i filtered_prefix_2 )) (PreH17 : ((Zlength (filtered_prefix_2)) = k)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((app (filtered_prefix_2) ((cons (0) ((@nil Z))))) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (k ÷ 2 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix 0 pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_5 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (pal: Z) (filtered_prefix_2: (@list Z)) (i: Z) (k: Z) (n: Z) (PreH1 : (i < (k ÷ 2 ))) (PreH2 : (valid_string s_l )) (PreH3 : (valid_string c_l )) (PreH4 : (valid_reverse_delete_input_112 s_l c_l )) (PreH5 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH6 : ((string_length (c_l)) < INT_MAX)) (PreH7 : (problem_112_pre_z s_l c_l )) (PreH8 : (n = (string_length (s_l)))) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (k ÷ 2 ))) (PreH13 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH14 : ((Zlength (filtered_prefix_2)) = k)) (PreH15 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix_2)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (1 <= k) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k ÷ 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k + 1 )) ” 
  &&  “ (0 <= ((k - 1 ) - i )) ” 
  &&  “ (((k - 1 ) - i ) < (k + 1 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix i pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (pal: Z) (filtered_prefix_2: (@list Z)) (i: Z) (k: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i < (k ÷ 2 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (k ÷ 2 ))) (PreH15 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH16 : ((Zlength (filtered_prefix_2)) = k)) (PreH17 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((c_string (filtered_prefix_2)) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (1 <= k) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k ÷ 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k + 1 )) ” 
  &&  “ (0 <= ((k - 1 ) - i )) ” 
  &&  “ (((k - 1 ) - i ) < (k + 1 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix i pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_6 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : ((Znth i (c_string (filtered_prefix_2)) 0) = (Znth ((k - 1 ) - i ) (c_string (filtered_prefix_2)) 0))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (1 <= k)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (0 <= i)) (PreH15 : (i < (k ÷ 2 ))) (PreH16 : (0 <= i)) (PreH17 : (i < (k + 1 ))) (PreH18 : (0 <= ((k - 1 ) - i ))) (PreH19 : (((k - 1 ) - i ) < (k + 1 ))) (PreH20 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH21 : ((Zlength (filtered_prefix_2)) = k)) (PreH22 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix_2)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (k ÷ 2 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (i + 1 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (PreH1 : ((Znth i (c_string (filtered_prefix_2)) 0) = (Znth ((k - 1 ) - i ) (c_string (filtered_prefix_2)) 0))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (1 <= k)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (0 <= i)) (PreH15 : (i < (k ÷ 2 ))) (PreH16 : (0 <= i)) (PreH17 : (i < (k + 1 ))) (PreH18 : (0 <= ((k - 1 ) - i ))) (PreH19 : (((k - 1 ) - i ) < (k + 1 ))) (PreH20 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH21 : ((Zlength (filtered_prefix_2)) = k)) (PreH22 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((c_string (filtered_prefix_2)) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (k ÷ 2 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (i + 1 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_7_1 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : ((Znth i (c_string (filtered_prefix_2)) 0) <> (Znth ((k - 1 ) - i ) (c_string (filtered_prefix_2)) 0))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (1 <= k)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (0 <= i)) (PreH15 : (i < (k ÷ 2 ))) (PreH16 : (0 <= i)) (PreH17 : (i < (k + 1 ))) (PreH18 : (0 <= ((k - 1 ) - i ))) (PreH19 : (((k - 1 ) - i ) < (k + 1 ))) (PreH20 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH21 : ((Zlength (filtered_prefix_2)) = k)) (PreH22 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix_2)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) 0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (PreH1 : ((Znth i (c_string (filtered_prefix_2)) 0) <> (Znth ((k - 1 ) - i ) (c_string (filtered_prefix_2)) 0))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (1 <= k)) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (0 <= i)) (PreH15 : (i < (k ÷ 2 ))) (PreH16 : (0 <= i)) (PreH17 : (i < (k + 1 ))) (PreH18 : (0 <= ((k - 1 ) - i ))) (PreH19 : (((k - 1 ) - i ) < (k + 1 ))) (PreH20 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH21 : ((Zlength (filtered_prefix_2)) = k)) (PreH22 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((c_string (filtered_prefix_2)) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) 0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_7_2 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (pal: Z) (filtered_prefix_2: (@list Z)) (i: Z) (k: Z) (n: Z) (PreH1 : (i >= (k ÷ 2 ))) (PreH2 : (valid_string s_l )) (PreH3 : (valid_string c_l )) (PreH4 : (valid_reverse_delete_input_112 s_l c_l )) (PreH5 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH6 : ((string_length (c_l)) < INT_MAX)) (PreH7 : (problem_112_pre_z s_l c_l )) (PreH8 : (n = (string_length (s_l)))) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= i)) (PreH12 : (i <= (k ÷ 2 ))) (PreH13 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH14 : ((Zlength (filtered_prefix_2)) = k)) (PreH15 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix_2)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (data: Z) (out: Z) (pal: Z) (filtered_prefix_2: (@list Z)) (i: Z) (k: Z) (n: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (i >= (k ÷ 2 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (0 <= i)) (PreH14 : (i <= (k ÷ 2 ))) (PreH15 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH16 : ((Zlength (filtered_prefix_2)) = k)) (PreH17 : (palindrome_scan_state_112 filtered_prefix_2 i pal )) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (PtrArray.undef_full data 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((c_string (filtered_prefix_2)) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.undef_full data 2 )
).

Definition reverse_delete_entail_wit_8 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH15 : ((Zlength (filtered_prefix_2)) = k)) (PreH16 : (palindrome_scan_state_112 filtered_prefix_2 (k ÷ 2 ) pal )) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (pal <> 0)) ,
  (CharArray.full retval 5 (bool_row_112 (true)) )
  **  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix_2)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (pal <> 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ ((pal_bool_112 (filtered_prefix)) = true) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full retval 5 (bool_row_112 (true)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH15 : ((Zlength (filtered_prefix_2)) = k)) (PreH16 : (palindrome_scan_state_112 filtered_prefix_2 (k ÷ 2 ) pal )) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (pal <> 0)) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((c_string (filtered_prefix_2)) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (pal <> 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ ((pal_bool_112 (filtered_prefix)) = true) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
).

Definition reverse_delete_entail_wit_9 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH15 : ((Zlength (filtered_prefix_2)) = k)) (PreH16 : (palindrome_scan_state_112 filtered_prefix_2 (k ÷ 2 ) pal )) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (pal = 0)) ,
  (CharArray.full retval 6 (bool_row_112 (false)) )
  **  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix_2)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (filtered_prefix: (@list Z)) ,
  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (pal = 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ ((pal_bool_112 (filtered_prefix)) = false) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full retval 6 (bool_row_112 (false)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix_2: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (filter_prefix_state_112 s_l c_l n filtered_prefix_2 )) (PreH15 : ((Zlength (filtered_prefix_2)) = k)) (PreH16 : (palindrome_scan_state_112 filtered_prefix_2 (k ÷ 2 ) pal )) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (pal = 0)) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
|--
  EX (filtered_prefix: (@list Z)) ,
  “ ((c_string (filtered_prefix_2)) = (c_string (filtered_prefix))) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (pal = 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ ((pal_bool_112 (filtered_prefix)) = false) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
).

Definition reverse_delete_return_wit_1 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data_2: Z) (filtered: Z) (truth: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= 5)) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (pal <> 0)) (PreH15 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH16 : ((Zlength (filtered_prefix)) = k)) (PreH17 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH18 : ((pal_bool_112 (filtered_prefix)) = true)) (PreH19 : (out <> 0)) (PreH20 : (data_2 <> 0)) ,
  (PtrArray.seg data_2 0 (1 + 1 ) (app ((cons (filtered) ((@nil Z)))) ((cons (truth) ((@nil Z))))) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 5 (bool_row_112 (true)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = 2) ” 
  &&  “ ((Zlength (output_ptrs)) = 2) ” 
  &&  “ (output_rows = (reverse_delete_rows_112 (s_l) (c_l))) ” 
  &&  “ (problem_112_spec_z s_l c_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  (PtrArray.seg data 0 2 output_ptrs )
  **  (CharArray.full (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) (output_rows) ((@nil Z))))) (Znth (0) (output_rows) ((@nil Z))) )
  **  (CharArray.undef_seg (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) (output_rows) ((@nil Z))))) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full (Znth (1) (output_ptrs) (0)) (Zlength ((Znth (1) (output_rows) ((@nil Z))))) (Znth (1) (output_rows) ((@nil Z))) )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data_2: Z) (filtered: Z) (truth: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= 5)) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (pal <> 0)) (PreH15 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH16 : ((Zlength (filtered_prefix)) = k)) (PreH17 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH18 : ((pal_bool_112 (filtered_prefix)) = true)) (PreH19 : (out <> 0)) (PreH20 : (data_2 <> 0)) ,
  (PtrArray.seg data_2 0 (1 + 1 ) (app ((cons (filtered) ((@nil Z)))) ((cons (truth) ((@nil Z))))) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 5 (bool_row_112 (true)) )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength ((reverse_delete_rows_112 (s_l) (c_l)))) = 2) ” 
  &&  “ ((Zlength (output_ptrs)) = 2) ” 
  &&  “ (problem_112_spec_z s_l c_l (reverse_delete_rows_112 (s_l) (c_l)) ) ”
  &&  (PtrArray.seg data_2 0 2 output_ptrs )
  **  (CharArray.full (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))))) (Znth (0) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))) )
  **  (CharArray.undef_seg (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))))) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full (Znth (1) (output_ptrs) (0)) (Zlength ((Znth (1) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))))) (Znth (1) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))) )
).

Definition reverse_delete_return_wit_2 := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data_2: Z) (filtered: Z) (truth: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= 6)) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (pal = 0)) (PreH15 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH16 : ((Zlength (filtered_prefix)) = k)) (PreH17 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH18 : ((pal_bool_112 (filtered_prefix)) = false)) (PreH19 : (out <> 0)) (PreH20 : (data_2 <> 0)) ,
  (PtrArray.seg data_2 0 (1 + 1 ) (app ((cons (filtered) ((@nil Z)))) ((cons (truth) ((@nil Z))))) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 6 (bool_row_112 (false)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = 2) ” 
  &&  “ ((Zlength (output_ptrs)) = 2) ” 
  &&  “ (output_rows = (reverse_delete_rows_112 (s_l) (c_l))) ” 
  &&  “ (problem_112_spec_z s_l c_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  (PtrArray.seg data 0 2 output_ptrs )
  **  (CharArray.full (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) (output_rows) ((@nil Z))))) (Znth (0) (output_rows) ((@nil Z))) )
  **  (CharArray.undef_seg (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) (output_rows) ((@nil Z))))) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full (Znth (1) (output_ptrs) (0)) (Zlength ((Znth (1) (output_rows) ((@nil Z))))) (Znth (1) (output_rows) ((@nil Z))) )
) \/
(
forall (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data_2: Z) (filtered: Z) (truth: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= 6)) (PreH4 : (0 <= (k + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n)) (PreH14 : (pal = 0)) (PreH15 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH16 : ((Zlength (filtered_prefix)) = k)) (PreH17 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH18 : ((pal_bool_112 (filtered_prefix)) = false)) (PreH19 : (out <> 0)) (PreH20 : (data_2 <> 0)) ,
  (PtrArray.seg data_2 0 (1 + 1 ) (app ((cons (filtered) ((@nil Z)))) ((cons (truth) ((@nil Z))))) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 6 (bool_row_112 (false)) )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength ((reverse_delete_rows_112 (s_l) (c_l)))) = 2) ” 
  &&  “ ((Zlength (output_ptrs)) = 2) ” 
  &&  “ (problem_112_spec_z s_l c_l (reverse_delete_rows_112 (s_l) (c_l)) ) ”
  &&  (PtrArray.seg data_2 0 2 output_ptrs )
  **  (CharArray.full (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))))) (Znth (0) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))) )
  **  (CharArray.undef_seg (Znth (0) (output_ptrs) (0)) (Zlength ((Znth (0) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))))) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full (Znth (1) (output_ptrs) (0)) (Zlength ((Znth (1) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))))) (Znth (1) ((reverse_delete_rows_112 (s_l) (c_l))) ((@nil Z))) )
).

Definition reverse_delete_partial_solve_wit_1_pure := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (valid_string s_l ) ” 
  &&  “ ((string_length (s_l)) < INT_MAX) ”
.

Definition reverse_delete_partial_solve_wit_1_aux := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) ,
  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (valid_string s_l ) ” 
  &&  “ ((string_length (s_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ”
  &&  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
.

Definition reverse_delete_partial_solve_wit_1 := reverse_delete_partial_solve_wit_1_pure -> reverse_delete_partial_solve_wit_1_aux.

Definition reverse_delete_partial_solve_wit_2_pure := 
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  ((( &( "filtered" ) )) # Ptr  |->_)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ ((retval + 1 ) > 0) ”
) \/
(
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (retval = (string_length (s_l)))) (PreH8 : (0 <= ((string_length (c_l)) + 1 ))) (PreH9 : (0 <= ((string_length (s_l)) + 1 ))) (PreH10 : (valid_string s_l )) (PreH11 : (valid_string c_l )) (PreH12 : (valid_reverse_delete_input_112 s_l c_l )) (PreH13 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH14 : ((string_length (c_l)) < INT_MAX)) (PreH15 : (problem_112_pre_z s_l c_l )) ,
  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "filtered" ) )) # Ptr  |->_)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
).

Definition reverse_delete_partial_solve_wit_2_pure_split_goal_1 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (1 >= INT_MIN)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (retval = (string_length (s_l)))) (PreH8 : (0 <= ((string_length (c_l)) + 1 ))) (PreH9 : (0 <= ((string_length (s_l)) + 1 ))) (PreH10 : (valid_string s_l )) (PreH11 : (valid_string c_l )) (PreH12 : (valid_reverse_delete_input_112 s_l c_l )) (PreH13 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH14 : ((string_length (c_l)) < INT_MAX)) (PreH15 : (problem_112_pre_z s_l c_l )) ,
  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "filtered" ) )) # Ptr  |->_)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition reverse_delete_partial_solve_wit_2_aux := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (s_l)))) (PreH2 : (0 <= ((string_length (c_l)) + 1 ))) (PreH3 : (0 <= ((string_length (s_l)) + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) ,
  (store_string s_pre s_l )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
|--
  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ ((retval + 1 ) > 0) ” 
  &&  “ (retval = (string_length (s_l))) ” 
  &&  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ”
  &&  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
.

Definition reverse_delete_partial_solve_wit_2 := reverse_delete_partial_solve_wit_2_pure -> reverse_delete_partial_solve_wit_2_aux.

Definition reverse_delete_partial_solve_wit_3 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = (string_length (s_l)))) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (s_l))) ” 
  &&  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
.

Definition reverse_delete_partial_solve_wit_4_pure := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (s_l)))) (PreH4 : (0 <= ((string_length (c_l)) + 1 ))) (PreH5 : (0 <= ((string_length (s_l)) + 1 ))) (PreH6 : (valid_string s_l )) (PreH7 : (valid_string c_l )) (PreH8 : (valid_reverse_delete_input_112 s_l c_l )) (PreH9 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH10 : ((string_length (c_l)) < INT_MAX)) (PreH11 : (problem_112_pre_z s_l c_l )) ,
  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  ((( &( "filtered" ) )) # Ptr  |-> retval_2)
  **  ((( &( "hit" ) )) # Ptr  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "pal" ) )) # Int  |-> 1)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= 2) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition reverse_delete_partial_solve_wit_4_aux := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (s_l)))) (PreH4 : (0 <= ((string_length (c_l)) + 1 ))) (PreH5 : (0 <= ((string_length (s_l)) + 1 ))) (PreH6 : (valid_string s_l )) (PreH7 : (valid_string c_l )) (PreH8 : (valid_reverse_delete_input_112 s_l c_l )) (PreH9 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH10 : ((string_length (c_l)) < INT_MAX)) (PreH11 : (problem_112_pre_z s_l c_l )) ,
  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
|--
  “ (0 <= 2) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (string_length (s_l))) ” 
  &&  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ”
  &&  ((&((retval_3)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_3)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
.

Definition reverse_delete_partial_solve_wit_4 := reverse_delete_partial_solve_wit_4_pure -> reverse_delete_partial_solve_wit_4_aux.

Definition reverse_delete_partial_solve_wit_5_pure := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (pal = 1)) (PreH13 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH14 : ((Zlength (filtered_prefix)) = k)) (PreH15 : (ch = (Znth (i) (s_l) (0)))) (PreH16 : (97 <= ch)) (PreH17 : (ch <= 122)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pal" ) )) # Int  |-> pal)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "filtered" ) )) # Ptr  |-> filtered)
  **  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
  **  ((( &( "hit" ) )) # Ptr  |->_)
|--
  “ (valid_string c_l ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ”
.

Definition reverse_delete_partial_solve_wit_5_aux := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (pal = 1)) (PreH13 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH14 : ((Zlength (filtered_prefix)) = k)) (PreH15 : (ch = (Znth (i) (s_l) (0)))) (PreH16 : (97 <= ch)) (PreH17 : (ch <= 122)) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) ,
  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (valid_string c_l ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (pal = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l i filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (ch = (Znth (i) (s_l) (0))) ” 
  &&  “ (97 <= ch) ” 
  &&  “ (ch <= 122) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (store_string c_pre c_l )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_partial_solve_wit_5 := reverse_delete_partial_solve_wit_5_pure -> reverse_delete_partial_solve_wit_5_aux.

Definition reverse_delete_partial_solve_wit_6 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (i: Z) (k: Z) (pal: Z) (ch: Z) (out: Z) (data: Z) (filtered: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (strchr_result c_l ch retval c_pre )) (PreH3 : (0 <= ((string_length (c_l)) + 1 ))) (PreH4 : (0 <= ((string_length (s_l)) + 1 ))) (PreH5 : (valid_string s_l )) (PreH6 : (valid_string c_l )) (PreH7 : (valid_reverse_delete_input_112 s_l c_l )) (PreH8 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH9 : ((string_length (c_l)) < INT_MAX)) (PreH10 : (problem_112_pre_z s_l c_l )) (PreH11 : (n = (string_length (s_l)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (pal = 1)) (PreH17 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH18 : ((Zlength (filtered_prefix)) = k)) (PreH19 : (ch = (Znth (i) (s_l) (0)))) (PreH20 : (97 <= ch)) (PreH21 : (ch <= 122)) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (store_string c_pre c_l )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
|--
  “ (retval = 0) ” 
  &&  “ (strchr_result c_l ch retval c_pre ) ” 
  &&  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (pal = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l i filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (ch = (Znth (i) (s_l) (0))) ” 
  &&  “ (97 <= ch) ” 
  &&  “ (ch <= 122) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((filtered + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.undef_missing_i filtered k k ((string_length (s_l)) + 1 ) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered k filtered_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_partial_solve_wit_7 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered: Z) (data: Z) (out: Z) (filtered_prefix: (@list Z)) (pal: Z) (k: Z) (i: Z) (n: Z) (PreH1 : (i >= n)) (PreH2 : (valid_string s_l )) (PreH3 : (valid_string c_l )) (PreH4 : (valid_reverse_delete_input_112 s_l c_l )) (PreH5 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH6 : ((string_length (c_l)) < INT_MAX)) (PreH7 : (problem_112_pre_z s_l c_l )) (PreH8 : (n = (string_length (s_l)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (pal = 1)) (PreH14 : (filter_prefix_state_112 s_l c_l i filtered_prefix )) (PreH15 : ((Zlength (filtered_prefix)) = k)) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) ,
  (CharArray.full filtered k filtered_prefix )
  **  (CharArray.undef_seg filtered k ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (pal = 1) ” 
  &&  “ (filter_prefix_state_112 s_l c_l i filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((filtered + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.undef_missing_i filtered k k ((string_length (s_l)) + 1 ) )
  **  (CharArray.full filtered k filtered_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_partial_solve_wit_8 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (1 <= k)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= i)) (PreH12 : (i < (k ÷ 2 ))) (PreH13 : (0 <= i)) (PreH14 : (i < (k + 1 ))) (PreH15 : (0 <= ((k - 1 ) - i ))) (PreH16 : (((k - 1 ) - i ) < (k + 1 ))) (PreH17 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH18 : ((Zlength (filtered_prefix)) = k)) (PreH19 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH20 : (out <> 0)) (PreH21 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (1 <= k) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k ÷ 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k + 1 )) ” 
  &&  “ (0 <= ((k - 1 ) - i )) ” 
  &&  “ (((k - 1 ) - i ) < (k + 1 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix i pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((filtered + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (c_string (filtered_prefix)) 0))
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.missing_i filtered i 0 (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_partial_solve_wit_9 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (i: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (valid_string s_l )) (PreH4 : (valid_string c_l )) (PreH5 : (valid_reverse_delete_input_112 s_l c_l )) (PreH6 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH7 : ((string_length (c_l)) < INT_MAX)) (PreH8 : (problem_112_pre_z s_l c_l )) (PreH9 : (n = (string_length (s_l)))) (PreH10 : (1 <= k)) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < (k ÷ 2 ))) (PreH15 : (0 <= i)) (PreH16 : (i < (k + 1 ))) (PreH17 : (0 <= ((k - 1 ) - i ))) (PreH18 : (((k - 1 ) - i ) < (k + 1 ))) (PreH19 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH20 : ((Zlength (filtered_prefix)) = k)) (PreH21 : (palindrome_scan_state_112 filtered_prefix i pal )) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (1 <= k) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k ÷ 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (k + 1 )) ” 
  &&  “ (0 <= ((k - 1 ) - i )) ” 
  &&  “ (((k - 1 ) - i ) < (k + 1 )) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix i pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((filtered + (((k - 1 ) - i ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((k - 1 ) - i ) (c_string (filtered_prefix)) 0))
  **  (CharArray.missing_i filtered ((k - 1 ) - i ) 0 (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
.

Definition reverse_delete_partial_solve_wit_10 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH11 : ((Zlength (filtered_prefix)) = k)) (PreH12 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) ,
  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (PtrArray.undef_full data 2 )
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (0 * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Definition reverse_delete_partial_solve_wit_11 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= (k + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH14 : ((Zlength (filtered_prefix)) = k)) (PreH15 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) (PreH18 : (pal <> 0)) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (pal <> 0) ”
  &&  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Definition reverse_delete_partial_solve_wit_12 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (truth: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (pal <> 0)) (PreH11 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH12 : ((Zlength (filtered_prefix)) = k)) (PreH13 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH14 : ((pal_bool_112 (filtered_prefix)) = true)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) ,
  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 5 (bool_row_112 (true)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (pal <> 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ ((pal_bool_112 (filtered_prefix)) = true) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (1 * sizeof(PTR) ) )) # Ptr  |->_)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 5 (bool_row_112 (true)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Definition reverse_delete_partial_solve_wit_13 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (PreH1 : (0 <= ((string_length (c_l)) + 1 ))) (PreH2 : (0 <= ((string_length (s_l)) + 1 ))) (PreH3 : (0 <= (k + 1 ))) (PreH4 : (valid_string s_l )) (PreH5 : (valid_string c_l )) (PreH6 : (valid_reverse_delete_input_112 s_l c_l )) (PreH7 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH8 : ((string_length (c_l)) < INT_MAX)) (PreH9 : (problem_112_pre_z s_l c_l )) (PreH10 : (n = (string_length (s_l)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n)) (PreH13 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH14 : ((Zlength (filtered_prefix)) = k)) (PreH15 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH16 : (out <> 0)) (PreH17 : (data <> 0)) (PreH18 : (pal = 0)) ,
  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (pal = 0) ”
  &&  (((data + (0 * sizeof(PTR) ) )) # Ptr  |-> filtered)
  **  (PtrArray.undef_missing_i data 0 0 2 )
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Definition reverse_delete_partial_solve_wit_14 := 
forall (c_pre: Z) (s_pre: Z) (c_l: (@list Z)) (s_l: (@list Z)) (filtered_prefix: (@list Z)) (n: Z) (k: Z) (pal: Z) (out: Z) (data: Z) (filtered: Z) (truth: Z) (PreH1 : (valid_string s_l )) (PreH2 : (valid_string c_l )) (PreH3 : (valid_reverse_delete_input_112 s_l c_l )) (PreH4 : (((string_length (s_l)) + 2 ) < INT_MAX)) (PreH5 : ((string_length (c_l)) < INT_MAX)) (PreH6 : (problem_112_pre_z s_l c_l )) (PreH7 : (n = (string_length (s_l)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (pal = 0)) (PreH11 : (filter_prefix_state_112 s_l c_l n filtered_prefix )) (PreH12 : ((Zlength (filtered_prefix)) = k)) (PreH13 : (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal )) (PreH14 : ((pal_bool_112 (filtered_prefix)) = false)) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) ,
  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (PtrArray.undef_seg data 1 2 )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 6 (bool_row_112 (false)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (store_string s_pre s_l )
  **  (store_string c_pre c_l )
|--
  “ (0 <= ((string_length (c_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (s_l)) + 1 )) ” 
  &&  “ (0 <= 6) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (valid_string s_l ) ” 
  &&  “ (valid_string c_l ) ” 
  &&  “ (valid_reverse_delete_input_112 s_l c_l ) ” 
  &&  “ (((string_length (s_l)) + 2 ) < INT_MAX) ” 
  &&  “ ((string_length (c_l)) < INT_MAX) ” 
  &&  “ (problem_112_pre_z s_l c_l ) ” 
  &&  “ (n = (string_length (s_l))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (pal = 0) ” 
  &&  “ (filter_prefix_state_112 s_l c_l n filtered_prefix ) ” 
  &&  “ ((Zlength (filtered_prefix)) = k) ” 
  &&  “ (palindrome_scan_state_112 filtered_prefix (k ÷ 2 ) pal ) ” 
  &&  “ ((pal_bool_112 (filtered_prefix)) = false) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ”
  &&  (((data + (1 * sizeof(PTR) ) )) # Ptr  |->_)
  **  (CharArray.full c_pre ((string_length (c_l)) + 1 ) (c_string (c_l)) )
  **  (CharArray.full s_pre ((string_length (s_l)) + 1 ) (c_string (s_l)) )
  **  (PtrArray.seg data 0 1 (cons (filtered) ((@nil Z))) )
  **  (CharArray.full filtered (k + 1 ) (c_string (filtered_prefix)) )
  **  (CharArray.undef_seg filtered (k + 1 ) ((string_length (s_l)) + 1 ) )
  **  (CharArray.full truth 6 (bool_row_112 (false)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_reverse_delete_safety_wit_1 : reverse_delete_safety_wit_1.
Axiom proof_of_reverse_delete_safety_wit_2 : reverse_delete_safety_wit_2.
Axiom proof_of_reverse_delete_safety_wit_3 : reverse_delete_safety_wit_3.
Axiom proof_of_reverse_delete_safety_wit_4 : reverse_delete_safety_wit_4.
Axiom proof_of_reverse_delete_safety_wit_5 : reverse_delete_safety_wit_5.
Axiom proof_of_reverse_delete_safety_wit_6 : reverse_delete_safety_wit_6.
Axiom proof_of_reverse_delete_safety_wit_7 : reverse_delete_safety_wit_7.
Axiom proof_of_reverse_delete_safety_wit_8 : reverse_delete_safety_wit_8.
Axiom proof_of_reverse_delete_safety_wit_9 : reverse_delete_safety_wit_9.
Axiom proof_of_reverse_delete_safety_wit_10 : reverse_delete_safety_wit_10.
Axiom proof_of_reverse_delete_safety_wit_11 : reverse_delete_safety_wit_11.
Axiom proof_of_reverse_delete_safety_wit_12 : reverse_delete_safety_wit_12.
Axiom proof_of_reverse_delete_safety_wit_13 : reverse_delete_safety_wit_13.
Axiom proof_of_reverse_delete_safety_wit_14 : reverse_delete_safety_wit_14.
Axiom proof_of_reverse_delete_safety_wit_15 : reverse_delete_safety_wit_15.
Axiom proof_of_reverse_delete_safety_wit_16 : reverse_delete_safety_wit_16.
Axiom proof_of_reverse_delete_safety_wit_17 : reverse_delete_safety_wit_17.
Axiom proof_of_reverse_delete_safety_wit_18 : reverse_delete_safety_wit_18.
Axiom proof_of_reverse_delete_safety_wit_19 : reverse_delete_safety_wit_19.
Axiom proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Axiom proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Axiom proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Axiom proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Axiom proof_of_reverse_delete_safety_wit_24 : reverse_delete_safety_wit_24.
Axiom proof_of_reverse_delete_safety_wit_25 : reverse_delete_safety_wit_25.
Axiom proof_of_reverse_delete_safety_wit_26 : reverse_delete_safety_wit_26.
Axiom proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Axiom proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Axiom proof_of_reverse_delete_entail_wit_3_1 : reverse_delete_entail_wit_3_1.
Axiom proof_of_reverse_delete_entail_wit_3_2 : reverse_delete_entail_wit_3_2.
Axiom proof_of_reverse_delete_entail_wit_4 : reverse_delete_entail_wit_4.
Axiom proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Axiom proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Axiom proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Axiom proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Axiom proof_of_reverse_delete_entail_wit_8 : reverse_delete_entail_wit_8.
Axiom proof_of_reverse_delete_entail_wit_9 : reverse_delete_entail_wit_9.
Axiom proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Axiom proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Axiom proof_of_reverse_delete_partial_solve_wit_1_pure : reverse_delete_partial_solve_wit_1_pure.
Axiom proof_of_reverse_delete_partial_solve_wit_1 : reverse_delete_partial_solve_wit_1.
Axiom proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Axiom proof_of_reverse_delete_partial_solve_wit_2 : reverse_delete_partial_solve_wit_2.
Axiom proof_of_reverse_delete_partial_solve_wit_3 : reverse_delete_partial_solve_wit_3.
Axiom proof_of_reverse_delete_partial_solve_wit_4_pure : reverse_delete_partial_solve_wit_4_pure.
Axiom proof_of_reverse_delete_partial_solve_wit_4 : reverse_delete_partial_solve_wit_4.
Axiom proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Axiom proof_of_reverse_delete_partial_solve_wit_5 : reverse_delete_partial_solve_wit_5.
Axiom proof_of_reverse_delete_partial_solve_wit_6 : reverse_delete_partial_solve_wit_6.
Axiom proof_of_reverse_delete_partial_solve_wit_7 : reverse_delete_partial_solve_wit_7.
Axiom proof_of_reverse_delete_partial_solve_wit_8 : reverse_delete_partial_solve_wit_8.
Axiom proof_of_reverse_delete_partial_solve_wit_9 : reverse_delete_partial_solve_wit_9.
Axiom proof_of_reverse_delete_partial_solve_wit_10 : reverse_delete_partial_solve_wit_10.
Axiom proof_of_reverse_delete_partial_solve_wit_11 : reverse_delete_partial_solve_wit_11.
Axiom proof_of_reverse_delete_partial_solve_wit_12 : reverse_delete_partial_solve_wit_12.
Axiom proof_of_reverse_delete_partial_solve_wit_13 : reverse_delete_partial_solve_wit_13.
Axiom proof_of_reverse_delete_partial_solve_wit_14 : reverse_delete_partial_solve_wit_14.

End VC_Correct.
