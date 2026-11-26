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
Require Import string_bridge.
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
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (music_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_2 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (music_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p017_parse_music_safety_wit_3 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (music_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_4 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "state" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 (retval_2 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_5 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 (retval_2 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_6 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= state)) (PreH13 : (state <= 5)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (output_l = (music_prefix_output (i) (l)))) (PreH18 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p017_parse_music_safety_wit_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_17_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= state)) (PreH14 : (state <= 5)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= i)) (PreH18 : (output_l = (music_prefix_output (i) (l)))) (PreH19 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_8 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_9 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_10 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_11 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_12 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 2)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_13 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_14 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_15 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 2)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_16 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_17 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_18 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_19 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_20 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_21 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_22 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_23 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_17_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= state)) (PreH14 : (state <= 5)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= i)) (PreH18 : (output_l = (music_prefix_output (i) (l)))) (PreH19 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_24 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p017_parse_music_safety_wit_25 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_26 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_27 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p017_parse_music_safety_wit_28 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 0)) (PreH2 : (state <> 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_29 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : (state = 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_30 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : (state = 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p017_parse_music_safety_wit_31 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_32 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 0)) (PreH2 : (state <> 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_33 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_34 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH3 : (state = 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : (state = 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size = (Zlength (output_l)))) (PreH21 : (0 <= output_size)) (PreH22 : (output_size <= i)) (PreH23 : (output_l = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_35 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : (state <> 0)) (PreH3 : (state <> 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_36 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_37 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH3 : (state = 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : (state = 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size = (Zlength (output_l)))) (PreH21 : (0 <= output_size)) (PreH22 : (output_size <= i)) (PreH23 : (output_l = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_38 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 1)) (PreH2 : (state <> 0)) (PreH3 : (state <> 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_39 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p017_parse_music_safety_wit_40 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size = (Zlength (output_l)))) (PreH22 : (0 <= output_size)) (PreH23 : (output_size <= i)) (PreH24 : (output_l = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_41 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size = (Zlength (output_l)))) (PreH21 : (0 <= output_size)) (PreH22 : (output_size <= i)) (PreH23 : (output_l = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ False ”
.

Definition p017_parse_music_safety_wit_42 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (124 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 124) ”
.

Definition p017_parse_music_safety_wit_43 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size = (Zlength (output_l)))) (PreH21 : (0 <= output_size)) (PreH22 : (output_size <= i)) (PreH23 : (output_l = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_44 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size = (Zlength (output_l)))) (PreH21 : (0 <= output_size)) (PreH22 : (output_size <= i)) (PreH23 : (output_l = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_45 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_46 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size = (Zlength (output_l)))) (PreH22 : (0 <= output_size)) (PreH23 : (output_size <= i)) (PreH24 : (output_l = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_47 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size = (Zlength (output_l)))) (PreH21 : (0 <= output_size)) (PreH22 : (output_size <= i)) (PreH23 : (output_l = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p017_parse_music_safety_wit_48 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size = (Zlength (output_l)))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i + 1 ))) (PreH16 : (output_l = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p017_parse_music_safety_wit_49 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= state)) (PreH13 : (state <= 5)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (output_l = (music_prefix_output (i) (l)))) (PreH18 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_50 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_17_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= state)) (PreH14 : (state <= 5)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= i)) (PreH18 : (output_l = (music_prefix_output (i) (l)))) (PreH19 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_51 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_52 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_53 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 1)) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_17_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= state)) (PreH14 : (state <= 5)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= i)) (PreH18 : (output_l = (music_prefix_output (i) (l)))) (PreH19 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_54 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 2)) (PreH2 : (state <> 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p017_parse_music_safety_wit_55 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_56 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_57 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 2)) (PreH2 : (state <> 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p017_parse_music_safety_wit_58 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_safety_wit_59 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p017_parse_music_safety_wit_60 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p017_parse_music_entail_wit_1 := 
(
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 0) ” 
  &&  “ (output_l = (music_prefix_output (0) (l))) ” 
  &&  “ (0 = (music_prefix_state (0) (l))) ”
  &&  ((( &( "music_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg retval_2 0 output_size output_l )
  **  (IntArray.undef_seg retval_2 output_size (len + 1 ) )
) \/
(
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (music_prefix_state (0) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output (0) (l)))) <= 0) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output (0) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 = (Zlength ((music_prefix_output (0) (l))))) ” 
  &&  “ (0 = (Zlength ((music_prefix_output (0) (l))))) ” 
  &&  “ (0 = (Zlength ((music_prefix_output (0) (l))))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (IntArray.seg retval_2 0 (Zlength ((music_prefix_output (0) (l)))) (music_prefix_output (0) (l)) )
  **  (IntArray.undef_seg retval_2 (Zlength ((music_prefix_output (0) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_1_split_goal_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (music_prefix_state (0) (l))) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_2 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength ((music_prefix_output (0) (l)))) <= 0) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_3 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (Zlength ((music_prefix_output (0) (l))))) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_4 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_5 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (Zlength ((music_prefix_output (0) (l))))) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_6 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (Zlength ((music_prefix_output (0) (l))))) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_7 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (Zlength ((music_prefix_output (0) (l))))) ”
.

Definition p017_parse_music_entail_wit_1_split_goal_spatial := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (music_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 (retval_3 + 1 ) )
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (IntArray.seg retval_2 0 (Zlength ((music_prefix_output (0) (l)))) (music_prefix_output (0) (l)) )
  **  (IntArray.undef_seg retval_2 (Zlength ((music_prefix_output (0) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_1 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_2 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_2_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_3 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_3_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_4 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_4_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_5 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (1 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (1 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_5_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_6 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (3 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (3 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (3 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_6_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 46)) (PreH2 : (state = 0)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_7 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (2 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (2 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (2 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (2 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_7_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_8 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (4 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (4 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (4 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_8_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_9 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_9_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_9_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH3 : (state = 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_10 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_10_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_10_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size_2 = (Zlength (output_l_2)))) (PreH20 : (0 <= output_size_2)) (PreH21 : (output_size_2 <= i)) (PreH22 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_11 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_11_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_11_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 46)) (PreH4 : (state = 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : (state = 0)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH8 : (i < len)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= len)) (PreH12 : ((len + 1 ) < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_17_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= state)) (PreH20 : (state <= 5)) (PreH21 : (output_size_2 = (Zlength (output_l_2)))) (PreH22 : (0 <= output_size_2)) (PreH23 : (output_size_2 <= i)) (PreH24 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH25 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_2_12 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 5) ” 
  &&  “ (5 <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ” 
  &&  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_2_12_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (5 = (music_prefix_state ((i + 1 )) (l))) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_prefix_output ((i + 1 )) (l))))) ”
.

Definition p017_parse_music_entail_wit_2_12_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 124)) (PreH2 : (state = 3)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (state <> 0)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= len)) (PreH11 : ((len + 1 ) < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_17_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= state)) (PreH19 : (state <= 5)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (0 <= output_size_2)) (PreH22 : (output_size_2 <= i)) (PreH23 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH24 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_3 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_l = (music_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (state = (music_prefix_state ((i + 1 )) (l))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength (output_l_2)) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength (output_l_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength (output_l_2)) <= (i + 1 )) ”
.

Definition p017_parse_music_entail_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength (output_l_2))) ”
.

Definition p017_parse_music_entail_wit_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_3_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength (output_l_2))) ”
.

Definition p017_parse_music_entail_wit_3_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength (output_l_2))) ”
.

Definition p017_parse_music_entail_wit_3_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength (output_l_2))) ”
.

Definition p017_parse_music_entail_wit_3_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= state)) (PreH12 : (state <= 5)) (PreH13 : (output_size_2 = (Zlength (output_l_2)))) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= (i + 1 ))) (PreH16 : (output_l_2 = (music_prefix_output ((i + 1 )) (l)))) (PreH17 : (state = (music_prefix_state ((i + 1 )) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_prefix_output ((i + 1 )) (l)))) (music_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((music_prefix_output ((i + 1 )) (l)))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_4_1 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (len + 1 )) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_4_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ”
.

Definition p017_parse_music_entail_wit_4_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_4_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_1_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_1_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (0 <= output_size_2)) (PreH18 : (output_size_2 <= i)) (PreH19 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (4) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_4_2 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (len + 1 )) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_4_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ”
.

Definition p017_parse_music_entail_wit_4_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_4_2_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_2_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_2_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_2_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (2) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_4_3 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (len + 1 )) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_4_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ”
.

Definition p017_parse_music_entail_wit_4_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_4_3_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_3_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_3_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_3_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (state = 4)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (i >= len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (0 <= output_size_2)) (PreH20 : (output_size_2 <= i)) (PreH21 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
.

Definition p017_parse_music_entail_wit_4_4 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (len + 1 )) ” 
  &&  “ (output_l = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ” 
  &&  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ” 
  &&  “ (output_size_2 = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
  &&  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
).

Definition p017_parse_music_entail_wit_4_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ ((Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) <= (len + 1 )) ”
.

Definition p017_parse_music_entail_wit_4_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (0 <= (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_4_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_entail_wit_4_4_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_4_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_4_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  “ (output_size_2 = (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l))))))) ”
.

Definition p017_parse_music_entail_wit_4_4_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state <> 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_l_2 = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 (len + 1 ) )
|--
  (IntArray.seg data 0 (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) (len + 1 ) )
.

Definition p017_parse_music_return_wit_1 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data_2: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= state)) (PreH10 : (state <= 5)) (PreH11 : (output_size_2 = (Zlength (output_l_2)))) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= (len + 1 ))) (PreH14 : (output_l_2 = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 (len + 1 ) )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data_2: Z) (state: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_17_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= state)) (PreH10 : (state <= 5)) (PreH11 : (output_size_2 = (Zlength (output_l_2)))) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= (len + 1 ))) (PreH14 : (output_l_2 = (music_final_output ((music_prefix_output (len) (l))) ((music_prefix_state (len) (l)))))) ,
  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 (len + 1 ) )
|--
  EX (output_l: (@list Z)) ,
  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= (len + 1 )) ” 
  &&  “ (problem_17_spec l output_l ) ”
  &&  (IntArray.seg data_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data_2 (Zlength (output_l)) (len + 1 ) )
).

Definition p017_parse_music_partial_solve_wit_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (PreH1 : (music_string_pre = orig)) (PreH2 : (0 <= len)) (PreH3 : ((len + 1 ) < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_17_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (music_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p017_parse_music_partial_solve_wit_2_pure := 
(
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (music_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (music_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p017_parse_music_partial_solve_wit_2_pure_split_goal_1 := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (music_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p017_parse_music_partial_solve_wit_2_aux := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (music_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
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
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
.

Definition p017_parse_music_partial_solve_wit_2 := p017_parse_music_partial_solve_wit_2_pure -> p017_parse_music_partial_solve_wit_2_aux.

Definition p017_parse_music_partial_solve_wit_3_pure := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (music_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "music_string" ) )) # Ptr  |-> music_string_pre)
|--
  “ ((retval + 1 ) >= 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p017_parse_music_partial_solve_wit_3_aux := 
forall (music_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (music_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
  &&  (CharArray.full music_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p017_parse_music_partial_solve_wit_3 := p017_parse_music_partial_solve_wit_3_pure -> p017_parse_music_partial_solve_wit_3_aux.

Definition p017_parse_music_partial_solve_wit_4 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_17_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= state)) (PreH13 : (state <= 5)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : (output_l = (music_prefix_output (i) (l)))) (PreH18 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_5 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p017_parse_music_partial_solve_wit_6 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 2)) (PreH2 : (state <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p017_parse_music_partial_solve_wit_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p017_parse_music_partial_solve_wit_8 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_9 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : (state = 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ (state = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_10 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : (state <> 0)) (PreH3 : (state <> 0)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= len)) (PreH9 : ((len + 1 ) < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_17_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= state)) (PreH17 : (state <= 5)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (0 <= output_size)) (PreH20 : (output_size <= i)) (PreH21 : (output_l = (music_prefix_output (i) (l)))) (PreH22 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_11 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 3)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (state <> 0)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= len)) (PreH10 : ((len + 1 ) < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_17_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= state)) (PreH18 : (state <= 5)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_l = (music_prefix_output (i) (l)))) (PreH23 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (state = 3) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (state <> 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
.

Definition p017_parse_music_partial_solve_wit_12 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 1)) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_17_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= state)) (PreH14 : (state <= 5)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= i)) (PreH18 : (output_l = (music_prefix_output (i) (l)))) (PreH19 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p017_parse_music_partial_solve_wit_13 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 2)) (PreH2 : (state <> 1)) (PreH3 : (i >= len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_17_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= state)) (PreH15 : (state <= 5)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_l = (music_prefix_output (i) (l)))) (PreH20 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p017_parse_music_partial_solve_wit_14 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (state: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (state = 4)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (i >= len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_17_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= state)) (PreH16 : (state <= 5)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (0 <= output_size)) (PreH19 : (output_size <= i)) (PreH20 : (output_l = (music_prefix_output (i) (l)))) (PreH21 : (state = (music_prefix_state (i) (l)))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (state = 4) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_17_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 5) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_l = (music_prefix_output (i) (l))) ” 
  &&  “ (state = (music_prefix_state (i) (l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) (len + 1 ) )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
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
Axiom proof_of_p017_parse_music_entail_wit_3 : p017_parse_music_entail_wit_3.
Axiom proof_of_p017_parse_music_entail_wit_4_1 : p017_parse_music_entail_wit_4_1.
Axiom proof_of_p017_parse_music_entail_wit_4_2 : p017_parse_music_entail_wit_4_2.
Axiom proof_of_p017_parse_music_entail_wit_4_3 : p017_parse_music_entail_wit_4_3.
Axiom proof_of_p017_parse_music_entail_wit_4_4 : p017_parse_music_entail_wit_4_4.
Axiom proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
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

End VC_Correct.
