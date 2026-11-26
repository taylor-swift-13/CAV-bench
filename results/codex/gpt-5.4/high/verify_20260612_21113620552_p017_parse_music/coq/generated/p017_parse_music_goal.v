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
Require Import SimpleC.EE.LLM_bench.Engineering.string.string_lib.
Require Import p017_parse_music.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import string_strategy_goal.
Require Import string_strategy_proof.

(*----- Function p017_parse_music -----*)

Definition p017_parse_music_safety_wit_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_2 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p017_parse_music_safety_wit_3 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_4 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "state" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 (retval_2 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_5 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 (retval_2 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_6 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p017_parse_music_safety_wit_7 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_8 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_9 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_10 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_11 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_12 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_13 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_14 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_15 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_16 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_17 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_18 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_19 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_20 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_21 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_22 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_23 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_24 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p017_parse_music_safety_wit_25 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_26 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_27 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_28 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_29 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_30 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p017_parse_music_safety_wit_31 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_32 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_33 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_34 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_35 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_36 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_37 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_38 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_39 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_40 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 3) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_41 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_42 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_43 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_44 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_45 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 3) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_46 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_47 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_48 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_49 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_50 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 3) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_51 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_52 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 4)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_53 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_54 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 3)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_55 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ ((Znth i (c_string (l)) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 1)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_56 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_57 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_58 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_59 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (state: Z) (out_size: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_60 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (state: Z) (out_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_61 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_62 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_63 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_64 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (state: Z) (out_size: Z) ,
  “ (state <> 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_65 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_66 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_67 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_68 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (state: Z) (out_size: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_69 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_70 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_71 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_entail_wit_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (retval_2 = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < (len + 1 )) ” 
  &&  “ (0 = (music_prefix_state (0) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (0) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (0) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (0) (l)))) <= 0) ” 
  &&  “ ((Zlength ((music_prefix_output (0) (l)))) < (len + 1 )) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (0) (l)))))
  **  (IntArray.seg retval_2 0 (Zlength ((music_prefix_output (0) (l)))) (music_prefix_output (0) (l)) )
  **  (IntArray.undef_seg retval_2 (Zlength ((music_prefix_output (0) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (state: Z) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_3 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_4 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_5 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (i) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_6 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_1 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_2 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size_2 (music_prefix_output (i) (l)) )
  **  (((data + (out_size_2 * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size_2 + 1 ) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_3 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size_2 (music_prefix_output (i) (l)) )
  **  (((data + (out_size_2 * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size_2 + 1 ) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_4 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size_2 (music_prefix_output (i) (l)) )
  **  (((data + (out_size_2 * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size_2 + 1 ) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_5 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ ((Znth i (c_string (l)) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (1 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_6 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ ((Znth i (c_string (l)) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (3 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_7 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ ((Znth i (c_string (l)) 0) = 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (2 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_8 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ ((Znth i (c_string (l)) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (4 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_9 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_10 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state <> 3) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_11 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_7_12 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (state: Z) (out_size_2: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output ((i + 1 )) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_8 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (state: Z) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (i) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) <= i) ” 
  &&  “ ((Zlength ((music_prefix_output (i) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (i) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (i) (l)))) (music_prefix_output (i) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (i) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_9 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (state: Z) (out_size_2: Z) ,
  “ (state = 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_10 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (state: Z) (out_size_2: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_11 := 
forall (music_string_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (state: Z) (out_size_2: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((0 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (len + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size (music_prefix_output (len) (l)) )
  **  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_12_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 1) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < (len + 1 )) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size_2 (music_prefix_output (len) (l)) )
  **  (((data + (out_size_2 * sizeof(INT) ) )) # Int  |-> 4)
  **  (IntArray.undef_seg data (out_size_2 + 1 ) (len + 1 ) )
|--
  EX (v: Z)  (i_addr_v: Z)  (n_addr_v: Z)  (out_addr_v: Z)  (out_size: Z)  (output_l: (@list Z))  (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (i = len) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ” 
  &&  “ (output_l = (music_output (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  (IntArray.seg data 0 v output_l )
  **  (IntArray.undef_seg data v (len + 1 ) )
.

Definition p017_parse_music_entail_wit_12_2 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 2) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < (len + 1 )) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size_2 (music_prefix_output (len) (l)) )
  **  (((data + (out_size_2 * sizeof(INT) ) )) # Int  |-> 2)
  **  (IntArray.undef_seg data (out_size_2 + 1 ) (len + 1 ) )
|--
  EX (v: Z)  (i_addr_v: Z)  (n_addr_v: Z)  (out_addr_v: Z)  (out_size: Z)  (output_l: (@list Z))  (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (i = len) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ” 
  &&  “ (output_l = (music_output (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  (IntArray.seg data 0 v output_l )
  **  (IntArray.undef_seg data v (len + 1 ) )
.

Definition p017_parse_music_entail_wit_12_3 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (out_size_2: Z) (out: Z) (data: Z) (out_data: Z) (state: Z) ,
  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = 4) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < (len + 1 )) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full_shape data (len + 1 ) )
  **  (IntArray.seg data 0 out_size_2 (music_prefix_output (len) (l)) )
  **  (((data + (out_size_2 * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (out_size_2 + 1 ) (len + 1 ) )
|--
  EX (v: Z)  (i_addr_v: Z)  (n_addr_v: Z)  (out_addr_v: Z)  (out_size: Z)  (output_l: (@list Z))  (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (i = len) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ” 
  &&  “ (output_l = (music_output (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  (IntArray.seg data 0 v output_l )
  **  (IntArray.undef_seg data v (len + 1 ) )
.

Definition p017_parse_music_entail_wit_12_4 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (state: Z) (out_size_2: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (music_string_pre <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (valid_string l ) ” 
  &&  “ ((string_length (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((0 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 127))) ” 
  &&  “ (state = (music_prefix_state (len) (l))) ” 
  &&  “ (out_size_2 = (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (len) (l))))) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) <= len) ” 
  &&  “ ((Zlength ((music_prefix_output (len) (l)))) < (len + 1 )) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (store_string music_string_pre l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength ((music_prefix_output (len) (l)))))
  **  (IntArray.seg data 0 (Zlength ((music_prefix_output (len) (l)))) (music_prefix_output (len) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output (len) (l)))) (len + 1 ) )
|--
  EX (v: Z)  (i_addr_v: Z)  (n_addr_v: Z)  (out_addr_v: Z)  (out_size: Z)  (output_l: (@list Z))  (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (i = len) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ” 
  &&  “ (output_l = (music_output (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  (IntArray.seg data 0 v output_l )
  **  (IntArray.undef_seg data v (len + 1 ) )
.

Definition p017_parse_music_return_wit_1 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (i: Z) (n: Z) (out_size: Z) (out_addr_v: Z) (n_addr_v: Z) (data_addr_v: Z) (i_addr_v: Z) (v: Z) ,
  “ (out <> 0) ” 
  &&  “ (i = n) ” 
  &&  “ (output_l_2 = (music_final_output ((music_prefix_output (n) (l))) ((music_prefix_state (n) (l))))) ” 
  &&  “ (output_l_2 = (music_output (l))) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  (IntArray.seg data_addr_v 0 v output_l_2 )
  **  (IntArray.undef_seg data_addr_v v (len + 1 ) )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) ,
  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p017_parse_music_partial_solve_wit_2_pure := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_partial_solve_wit_2_aux := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p017_parse_music_partial_solve_wit_2 := p017_parse_music_partial_solve_wit_2_pure -> p017_parse_music_partial_solve_wit_2_aux.

Definition p017_parse_music_partial_solve_wit_3_pure := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ ((retval + 1 ) >= 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p017_parse_music_partial_solve_wit_3_aux := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((retval + 1 ) >= 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p017_parse_music_partial_solve_wit_3 := p017_parse_music_partial_solve_wit_3_pure -> p017_parse_music_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_p017_parse_music_safety_wit_1 : p017_parse_music_safety_wit_1.
Axiom proof_of_p017_parse_music_safety_wit_2 : p017_parse_music_safety_wit_2.
Axiom proof_of_p017_parse_music_safety_wit_3 : p017_parse_music_safety_wit_3.
Axiom proof_of_p017_parse_music_safety_wit_4 : p017_parse_music_safety_wit_4.
Axiom proof_of_p017_parse_music_safety_wit_5 : p017_parse_music_safety_wit_5.
Axiom proof_of_p017_parse_music_safety_wit_6 : p017_parse_music_safety_wit_6.
Axiom proof_of_p017_parse_music_safety_wit_7 : p017_parse_music_safety_wit_7.
Axiom proof_of_p017_parse_music_safety_wit_8 : p017_parse_music_safety_wit_8.
Axiom proof_of_p017_parse_music_safety_wit_9 : p017_parse_music_safety_wit_9.
Axiom proof_of_p017_parse_music_safety_wit_10 : p017_parse_music_safety_wit_10.
Axiom proof_of_p017_parse_music_safety_wit_11 : p017_parse_music_safety_wit_11.
Axiom proof_of_p017_parse_music_safety_wit_12 : p017_parse_music_safety_wit_12.
Axiom proof_of_p017_parse_music_safety_wit_13 : p017_parse_music_safety_wit_13.
Axiom proof_of_p017_parse_music_safety_wit_14 : p017_parse_music_safety_wit_14.
Axiom proof_of_p017_parse_music_safety_wit_15 : p017_parse_music_safety_wit_15.
Axiom proof_of_p017_parse_music_safety_wit_16 : p017_parse_music_safety_wit_16.
Axiom proof_of_p017_parse_music_safety_wit_17 : p017_parse_music_safety_wit_17.
Axiom proof_of_p017_parse_music_safety_wit_18 : p017_parse_music_safety_wit_18.
Axiom proof_of_p017_parse_music_safety_wit_19 : p017_parse_music_safety_wit_19.
Axiom proof_of_p017_parse_music_safety_wit_20 : p017_parse_music_safety_wit_20.
Axiom proof_of_p017_parse_music_safety_wit_21 : p017_parse_music_safety_wit_21.
Axiom proof_of_p017_parse_music_safety_wit_22 : p017_parse_music_safety_wit_22.
Axiom proof_of_p017_parse_music_safety_wit_23 : p017_parse_music_safety_wit_23.
Axiom proof_of_p017_parse_music_safety_wit_24 : p017_parse_music_safety_wit_24.
Axiom proof_of_p017_parse_music_safety_wit_25 : p017_parse_music_safety_wit_25.
Axiom proof_of_p017_parse_music_safety_wit_26 : p017_parse_music_safety_wit_26.
Axiom proof_of_p017_parse_music_safety_wit_27 : p017_parse_music_safety_wit_27.
Axiom proof_of_p017_parse_music_safety_wit_28 : p017_parse_music_safety_wit_28.
Axiom proof_of_p017_parse_music_safety_wit_29 : p017_parse_music_safety_wit_29.
Axiom proof_of_p017_parse_music_safety_wit_30 : p017_parse_music_safety_wit_30.
Axiom proof_of_p017_parse_music_safety_wit_31 : p017_parse_music_safety_wit_31.
Axiom proof_of_p017_parse_music_safety_wit_32 : p017_parse_music_safety_wit_32.
Axiom proof_of_p017_parse_music_safety_wit_33 : p017_parse_music_safety_wit_33.
Axiom proof_of_p017_parse_music_safety_wit_34 : p017_parse_music_safety_wit_34.
Axiom proof_of_p017_parse_music_safety_wit_35 : p017_parse_music_safety_wit_35.
Axiom proof_of_p017_parse_music_safety_wit_36 : p017_parse_music_safety_wit_36.
Axiom proof_of_p017_parse_music_safety_wit_37 : p017_parse_music_safety_wit_37.
Axiom proof_of_p017_parse_music_safety_wit_38 : p017_parse_music_safety_wit_38.
Axiom proof_of_p017_parse_music_safety_wit_39 : p017_parse_music_safety_wit_39.
Axiom proof_of_p017_parse_music_safety_wit_40 : p017_parse_music_safety_wit_40.
Axiom proof_of_p017_parse_music_safety_wit_41 : p017_parse_music_safety_wit_41.
Axiom proof_of_p017_parse_music_safety_wit_42 : p017_parse_music_safety_wit_42.
Axiom proof_of_p017_parse_music_safety_wit_43 : p017_parse_music_safety_wit_43.
Axiom proof_of_p017_parse_music_safety_wit_44 : p017_parse_music_safety_wit_44.
Axiom proof_of_p017_parse_music_safety_wit_45 : p017_parse_music_safety_wit_45.
Axiom proof_of_p017_parse_music_safety_wit_46 : p017_parse_music_safety_wit_46.
Axiom proof_of_p017_parse_music_safety_wit_47 : p017_parse_music_safety_wit_47.
Axiom proof_of_p017_parse_music_safety_wit_48 : p017_parse_music_safety_wit_48.
Axiom proof_of_p017_parse_music_safety_wit_49 : p017_parse_music_safety_wit_49.
Axiom proof_of_p017_parse_music_safety_wit_50 : p017_parse_music_safety_wit_50.
Axiom proof_of_p017_parse_music_safety_wit_51 : p017_parse_music_safety_wit_51.
Axiom proof_of_p017_parse_music_safety_wit_52 : p017_parse_music_safety_wit_52.
Axiom proof_of_p017_parse_music_safety_wit_53 : p017_parse_music_safety_wit_53.
Axiom proof_of_p017_parse_music_safety_wit_54 : p017_parse_music_safety_wit_54.
Axiom proof_of_p017_parse_music_safety_wit_55 : p017_parse_music_safety_wit_55.
Axiom proof_of_p017_parse_music_safety_wit_56 : p017_parse_music_safety_wit_56.
Axiom proof_of_p017_parse_music_safety_wit_57 : p017_parse_music_safety_wit_57.
Axiom proof_of_p017_parse_music_safety_wit_58 : p017_parse_music_safety_wit_58.
Axiom proof_of_p017_parse_music_safety_wit_59 : p017_parse_music_safety_wit_59.
Axiom proof_of_p017_parse_music_safety_wit_60 : p017_parse_music_safety_wit_60.
Axiom proof_of_p017_parse_music_safety_wit_61 : p017_parse_music_safety_wit_61.
Axiom proof_of_p017_parse_music_safety_wit_62 : p017_parse_music_safety_wit_62.
Axiom proof_of_p017_parse_music_safety_wit_63 : p017_parse_music_safety_wit_63.
Axiom proof_of_p017_parse_music_safety_wit_64 : p017_parse_music_safety_wit_64.
Axiom proof_of_p017_parse_music_safety_wit_65 : p017_parse_music_safety_wit_65.
Axiom proof_of_p017_parse_music_safety_wit_66 : p017_parse_music_safety_wit_66.
Axiom proof_of_p017_parse_music_safety_wit_67 : p017_parse_music_safety_wit_67.
Axiom proof_of_p017_parse_music_safety_wit_68 : p017_parse_music_safety_wit_68.
Axiom proof_of_p017_parse_music_safety_wit_69 : p017_parse_music_safety_wit_69.
Axiom proof_of_p017_parse_music_safety_wit_70 : p017_parse_music_safety_wit_70.
Axiom proof_of_p017_parse_music_safety_wit_71 : p017_parse_music_safety_wit_71.
Axiom proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Axiom proof_of_p017_parse_music_entail_wit_2 : p017_parse_music_entail_wit_2.
Axiom proof_of_p017_parse_music_entail_wit_3 : p017_parse_music_entail_wit_3.
Axiom proof_of_p017_parse_music_entail_wit_4 : p017_parse_music_entail_wit_4.
Axiom proof_of_p017_parse_music_entail_wit_5 : p017_parse_music_entail_wit_5.
Axiom proof_of_p017_parse_music_entail_wit_6 : p017_parse_music_entail_wit_6.
Axiom proof_of_p017_parse_music_entail_wit_7_1 : p017_parse_music_entail_wit_7_1.
Axiom proof_of_p017_parse_music_entail_wit_7_2 : p017_parse_music_entail_wit_7_2.
Axiom proof_of_p017_parse_music_entail_wit_7_3 : p017_parse_music_entail_wit_7_3.
Axiom proof_of_p017_parse_music_entail_wit_7_4 : p017_parse_music_entail_wit_7_4.
Axiom proof_of_p017_parse_music_entail_wit_7_5 : p017_parse_music_entail_wit_7_5.
Axiom proof_of_p017_parse_music_entail_wit_7_6 : p017_parse_music_entail_wit_7_6.
Axiom proof_of_p017_parse_music_entail_wit_7_7 : p017_parse_music_entail_wit_7_7.
Axiom proof_of_p017_parse_music_entail_wit_7_8 : p017_parse_music_entail_wit_7_8.
Axiom proof_of_p017_parse_music_entail_wit_7_9 : p017_parse_music_entail_wit_7_9.
Axiom proof_of_p017_parse_music_entail_wit_7_10 : p017_parse_music_entail_wit_7_10.
Axiom proof_of_p017_parse_music_entail_wit_7_11 : p017_parse_music_entail_wit_7_11.
Axiom proof_of_p017_parse_music_entail_wit_7_12 : p017_parse_music_entail_wit_7_12.
Axiom proof_of_p017_parse_music_entail_wit_8 : p017_parse_music_entail_wit_8.
Axiom proof_of_p017_parse_music_entail_wit_9 : p017_parse_music_entail_wit_9.
Axiom proof_of_p017_parse_music_entail_wit_10 : p017_parse_music_entail_wit_10.
Axiom proof_of_p017_parse_music_entail_wit_11 : p017_parse_music_entail_wit_11.
Axiom proof_of_p017_parse_music_entail_wit_12_1 : p017_parse_music_entail_wit_12_1.
Axiom proof_of_p017_parse_music_entail_wit_12_2 : p017_parse_music_entail_wit_12_2.
Axiom proof_of_p017_parse_music_entail_wit_12_3 : p017_parse_music_entail_wit_12_3.
Axiom proof_of_p017_parse_music_entail_wit_12_4 : p017_parse_music_entail_wit_12_4.
Axiom proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Axiom proof_of_p017_parse_music_partial_solve_wit_1 : p017_parse_music_partial_solve_wit_1.
Axiom proof_of_p017_parse_music_partial_solve_wit_2_pure : p017_parse_music_partial_solve_wit_2_pure.
Axiom proof_of_p017_parse_music_partial_solve_wit_2 : p017_parse_music_partial_solve_wit_2.
Axiom proof_of_p017_parse_music_partial_solve_wit_3_pure : p017_parse_music_partial_solve_wit_3_pure.
Axiom proof_of_p017_parse_music_partial_solve_wit_3 : p017_parse_music_partial_solve_wit_3.

End VC_Correct.
