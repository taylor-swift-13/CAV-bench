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
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p017_parse_music_safety_wit_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p017_parse_music_safety_wit_8 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_9 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_10 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_11 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_12 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_13 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_14 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_15 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_16 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_17 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_18 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_19 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_20 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_21 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_22 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_23 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_24 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_25 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_26 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_27 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_28 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_29 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_30 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_31 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_32 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_33 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p017_parse_music_safety_wit_34 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p017_parse_music_safety_wit_35 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_36 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_37 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_38 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_39 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_40 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_41 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_42 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_43 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_44 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_45 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p017_parse_music_safety_wit_46 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p017_parse_music_safety_wit_47 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_48 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_49 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_50 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_51 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_52 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_53 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_54 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_55 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_56 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_57 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_58 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_59 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_60 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_61 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_62 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_63 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_64 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_65 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_66 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_67 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_68 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_69 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_70 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_71 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_72 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_73 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_74 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_75 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_76 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_77 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_78 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_79 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_80 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_81 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_82 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_83 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 5)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_84 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 4)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_85 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 4)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_86 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_87 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 3)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_88 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 3)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_89 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_90 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_91 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_92 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_93 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_94 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_95 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_96 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_97 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_98 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_99 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_100 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_101 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_102 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_103 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_104 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_105 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_106 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_107 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_108 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_109 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_110 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_111 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_112 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_113 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "data" ) )) # Ptr  |-> data_ptr)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_entail_wit_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 = len) ” 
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
  &&  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output (0) (l))) ” 
  &&  “ (0 = (music_prefix_state (0) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= 0) ” 
  &&  “ ((out_size + 1 ) <= 0) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg retval_2 0 out_size output_l )
  **  (IntArray.undef_seg retval_2 out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output (0) (l))) ” 
  &&  “ (0 = (music_prefix_state (0) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= 0) ” 
  &&  “ (0 <> 1) ” 
  &&  “ (0 <> 2) ” 
  &&  “ (0 <> 4) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg retval_2 0 out_size output_l )
  **  (IntArray.undef_seg retval_2 out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_1 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <> 1) ” 
  &&  “ (0 <> 2) ” 
  &&  “ (0 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_2 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <> 1) ” 
  &&  “ (0 <> 2) ” 
  &&  “ (0 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_3 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size_2 + 1 ) (app (output_l_2) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size_2 + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <> 1) ” 
  &&  “ (0 <> 2) ” 
  &&  “ (0 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_4 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size_2 + 1 ) (app (output_l_2) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size_2 + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <> 1) ” 
  &&  “ (0 <> 2) ” 
  &&  “ (0 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_5 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size_2 + 1 ) (app (output_l_2) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size_2 + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (0 <> 1) ” 
  &&  “ (0 <> 2) ” 
  &&  “ (0 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_6 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (1 <> 1) ” 
  &&  “ (1 <> 2) ” 
  &&  “ (1 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (1 <> 1) ” 
  &&  “ (1 <> 2) ” 
  &&  “ (1 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_8 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (3 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (3 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (3 <> 1) ” 
  &&  “ (3 <> 2) ” 
  &&  “ (3 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_9 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (3 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (3 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (3 <> 1) ” 
  &&  “ (3 <> 2) ” 
  &&  “ (3 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_10 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (2 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (2 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (2 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (2 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (2 <> 1) ” 
  &&  “ (2 <> 2) ” 
  &&  “ (2 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_11 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (4 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (4 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (4 <> 1) ” 
  &&  “ (4 <> 2) ” 
  &&  “ (4 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_12 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (4 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (4 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (4 <> 1) ” 
  &&  “ (4 <> 2) ” 
  &&  “ (4 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_13 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_14 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_15 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 124) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_16 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_17 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_18 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ ((out_size_2 + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_entail_wit_2_19 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size_2: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data_ptr 0 out_size_2 output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size_2 (len + 1 ) )
|--
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
  ||
  (EX (out_size: Z)  (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (5 <> 1) ” 
  &&  “ (5 <> 2) ” 
  &&  “ (5 <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) ))
.

Definition p017_parse_music_return_wit_1 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l_2) ((cons (4) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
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

Definition p017_parse_music_return_wit_2 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l_2) ((cons (2) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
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

Definition p017_parse_music_return_wit_3 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (IntArray.seg data_ptr 0 (out_size + 1 ) (app (output_l_2) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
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

Definition p017_parse_music_return_wit_4 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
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

Definition p017_parse_music_return_wit_5 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l_2: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state <> 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l_2 = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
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

Definition p017_parse_music_partial_solve_wit_4 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_5 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_6 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((data_ptr + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
.

Definition p017_parse_music_partial_solve_wit_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((data_ptr + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
.

Definition p017_parse_music_partial_solve_wit_8 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((data_ptr + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
.

Definition p017_parse_music_partial_solve_wit_9 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_10 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_11 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_12 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_13 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_14 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 4) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_15 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((orig + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_16 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((data_ptr + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
.

Definition p017_parse_music_partial_solve_wit_17 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((data_ptr + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
.

Definition p017_parse_music_partial_solve_wit_18 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (out_size: Z) (output_l: (@list Z)) (state: Z) (i: Z) (data_ptr: Z) ,
  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
  **  (IntArray.undef_seg data_ptr out_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ ((out_size + 1 ) <= i) ”
  &&  (((data_ptr + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_ptr (out_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_ptr 0 out_size output_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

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
Axiom proof_of_p017_parse_music_safety_wit_72 : p017_parse_music_safety_wit_72.
Axiom proof_of_p017_parse_music_safety_wit_73 : p017_parse_music_safety_wit_73.
Axiom proof_of_p017_parse_music_safety_wit_74 : p017_parse_music_safety_wit_74.
Axiom proof_of_p017_parse_music_safety_wit_75 : p017_parse_music_safety_wit_75.
Axiom proof_of_p017_parse_music_safety_wit_76 : p017_parse_music_safety_wit_76.
Axiom proof_of_p017_parse_music_safety_wit_77 : p017_parse_music_safety_wit_77.
Axiom proof_of_p017_parse_music_safety_wit_78 : p017_parse_music_safety_wit_78.
Axiom proof_of_p017_parse_music_safety_wit_79 : p017_parse_music_safety_wit_79.
Axiom proof_of_p017_parse_music_safety_wit_80 : p017_parse_music_safety_wit_80.
Axiom proof_of_p017_parse_music_safety_wit_81 : p017_parse_music_safety_wit_81.
Axiom proof_of_p017_parse_music_safety_wit_82 : p017_parse_music_safety_wit_82.
Axiom proof_of_p017_parse_music_safety_wit_83 : p017_parse_music_safety_wit_83.
Axiom proof_of_p017_parse_music_safety_wit_84 : p017_parse_music_safety_wit_84.
Axiom proof_of_p017_parse_music_safety_wit_85 : p017_parse_music_safety_wit_85.
Axiom proof_of_p017_parse_music_safety_wit_86 : p017_parse_music_safety_wit_86.
Axiom proof_of_p017_parse_music_safety_wit_87 : p017_parse_music_safety_wit_87.
Axiom proof_of_p017_parse_music_safety_wit_88 : p017_parse_music_safety_wit_88.
Axiom proof_of_p017_parse_music_safety_wit_89 : p017_parse_music_safety_wit_89.
Axiom proof_of_p017_parse_music_safety_wit_90 : p017_parse_music_safety_wit_90.
Axiom proof_of_p017_parse_music_safety_wit_91 : p017_parse_music_safety_wit_91.
Axiom proof_of_p017_parse_music_safety_wit_92 : p017_parse_music_safety_wit_92.
Axiom proof_of_p017_parse_music_safety_wit_93 : p017_parse_music_safety_wit_93.
Axiom proof_of_p017_parse_music_safety_wit_94 : p017_parse_music_safety_wit_94.
Axiom proof_of_p017_parse_music_safety_wit_95 : p017_parse_music_safety_wit_95.
Axiom proof_of_p017_parse_music_safety_wit_96 : p017_parse_music_safety_wit_96.
Axiom proof_of_p017_parse_music_safety_wit_97 : p017_parse_music_safety_wit_97.
Axiom proof_of_p017_parse_music_safety_wit_98 : p017_parse_music_safety_wit_98.
Axiom proof_of_p017_parse_music_safety_wit_99 : p017_parse_music_safety_wit_99.
Axiom proof_of_p017_parse_music_safety_wit_100 : p017_parse_music_safety_wit_100.
Axiom proof_of_p017_parse_music_safety_wit_101 : p017_parse_music_safety_wit_101.
Axiom proof_of_p017_parse_music_safety_wit_102 : p017_parse_music_safety_wit_102.
Axiom proof_of_p017_parse_music_safety_wit_103 : p017_parse_music_safety_wit_103.
Axiom proof_of_p017_parse_music_safety_wit_104 : p017_parse_music_safety_wit_104.
Axiom proof_of_p017_parse_music_safety_wit_105 : p017_parse_music_safety_wit_105.
Axiom proof_of_p017_parse_music_safety_wit_106 : p017_parse_music_safety_wit_106.
Axiom proof_of_p017_parse_music_safety_wit_107 : p017_parse_music_safety_wit_107.
Axiom proof_of_p017_parse_music_safety_wit_108 : p017_parse_music_safety_wit_108.
Axiom proof_of_p017_parse_music_safety_wit_109 : p017_parse_music_safety_wit_109.
Axiom proof_of_p017_parse_music_safety_wit_110 : p017_parse_music_safety_wit_110.
Axiom proof_of_p017_parse_music_safety_wit_111 : p017_parse_music_safety_wit_111.
Axiom proof_of_p017_parse_music_safety_wit_112 : p017_parse_music_safety_wit_112.
Axiom proof_of_p017_parse_music_safety_wit_113 : p017_parse_music_safety_wit_113.
Axiom proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Axiom proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Axiom proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Axiom proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Axiom proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Axiom proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Axiom proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Axiom proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Axiom proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Axiom proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Axiom proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Axiom proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Axiom proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Axiom proof_of_p017_parse_music_entail_wit_2_13 : p017_parse_music_entail_wit_2_13.
Axiom proof_of_p017_parse_music_entail_wit_2_14 : p017_parse_music_entail_wit_2_14.
Axiom proof_of_p017_parse_music_entail_wit_2_15 : p017_parse_music_entail_wit_2_15.
Axiom proof_of_p017_parse_music_entail_wit_2_16 : p017_parse_music_entail_wit_2_16.
Axiom proof_of_p017_parse_music_entail_wit_2_17 : p017_parse_music_entail_wit_2_17.
Axiom proof_of_p017_parse_music_entail_wit_2_18 : p017_parse_music_entail_wit_2_18.
Axiom proof_of_p017_parse_music_entail_wit_2_19 : p017_parse_music_entail_wit_2_19.
Axiom proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Axiom proof_of_p017_parse_music_return_wit_2 : p017_parse_music_return_wit_2.
Axiom proof_of_p017_parse_music_return_wit_3 : p017_parse_music_return_wit_3.
Axiom proof_of_p017_parse_music_return_wit_4 : p017_parse_music_return_wit_4.
Axiom proof_of_p017_parse_music_return_wit_5 : p017_parse_music_return_wit_5.
Axiom proof_of_p017_parse_music_partial_solve_wit_1 : p017_parse_music_partial_solve_wit_1.
Axiom proof_of_p017_parse_music_partial_solve_wit_2_pure : p017_parse_music_partial_solve_wit_2_pure.
Axiom proof_of_p017_parse_music_partial_solve_wit_2 : p017_parse_music_partial_solve_wit_2.
Axiom proof_of_p017_parse_music_partial_solve_wit_3_pure : p017_parse_music_partial_solve_wit_3_pure.
Axiom proof_of_p017_parse_music_partial_solve_wit_3 : p017_parse_music_partial_solve_wit_3.
Axiom proof_of_p017_parse_music_partial_solve_wit_4 : p017_parse_music_partial_solve_wit_4.
Axiom proof_of_p017_parse_music_partial_solve_wit_5 : p017_parse_music_partial_solve_wit_5.
Axiom proof_of_p017_parse_music_partial_solve_wit_6 : p017_parse_music_partial_solve_wit_6.
Axiom proof_of_p017_parse_music_partial_solve_wit_7 : p017_parse_music_partial_solve_wit_7.
Axiom proof_of_p017_parse_music_partial_solve_wit_8 : p017_parse_music_partial_solve_wit_8.
Axiom proof_of_p017_parse_music_partial_solve_wit_9 : p017_parse_music_partial_solve_wit_9.
Axiom proof_of_p017_parse_music_partial_solve_wit_10 : p017_parse_music_partial_solve_wit_10.
Axiom proof_of_p017_parse_music_partial_solve_wit_11 : p017_parse_music_partial_solve_wit_11.
Axiom proof_of_p017_parse_music_partial_solve_wit_12 : p017_parse_music_partial_solve_wit_12.
Axiom proof_of_p017_parse_music_partial_solve_wit_13 : p017_parse_music_partial_solve_wit_13.
Axiom proof_of_p017_parse_music_partial_solve_wit_14 : p017_parse_music_partial_solve_wit_14.
Axiom proof_of_p017_parse_music_partial_solve_wit_15 : p017_parse_music_partial_solve_wit_15.
Axiom proof_of_p017_parse_music_partial_solve_wit_16 : p017_parse_music_partial_solve_wit_16.
Axiom proof_of_p017_parse_music_partial_solve_wit_17 : p017_parse_music_partial_solve_wit_17.
Axiom proof_of_p017_parse_music_partial_solve_wit_18 : p017_parse_music_partial_solve_wit_18.

End VC_Correct.
