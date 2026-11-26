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
Require Import p006_parse_nested_parens.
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

(*----- Function p006_parse_nested_parens -----*)

Definition p006_parse_nested_parens_safety_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_2 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_3 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "max_level" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_4 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "in_group" ) )) # Int  |->_)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_5 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_6 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_7 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_8 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_9 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_10 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_11 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_12 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_13 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_14 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_15 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_16 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_17 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_18 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_19 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_20 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_21 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_22 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_23 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_24 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_25 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_26 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l)) + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_entail_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < (len + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (0) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 0) ” 
  &&  “ ((0 <> 0) -> (output_size < 0)) ” 
  &&  “ (0 = (paren_prefix_level (0) (l))) ” 
  &&  “ (0 = (paren_prefix_max (0) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group (0) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (0 + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg retval_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg retval_2 (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_entail_wit_2_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data 0 ((Zlength (output_l_2)) + 1 ) (app (output_l_2) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data output_size_2 (Zlength (output_l_2)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((0 <> 0) -> (output_size < (i + 1 ))) ” 
  &&  “ (0 = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_entail_wit_2_2 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg data (Zlength (output_l_2)) len )
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((in_group <> 0) -> (output_size < (i + 1 ))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= (i + 1 )) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_entail_wit_2_3 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg data (Zlength (output_l_2)) len )
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((1 <> 0) -> (output_size < (i + 1 ))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_entail_wit_2_4 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg data (Zlength (output_l_2)) len )
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((1 <> 0) -> (output_size < (i + 1 ))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_entail_wit_2_5 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg data (Zlength (output_l_2)) len )
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((1 <> 0) -> (output_size < (i + 1 ))) ” 
  &&  “ ((level - 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 <= (level - 1 )) ” 
  &&  “ ((level - 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_entail_wit_2_6 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg data (Zlength (output_l_2)) len )
|--
  EX (output_size: Z)  (output_l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((1 <> 0) -> (output_size < (i + 1 ))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= (i + 1 )) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= ((i + 1 ) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_return_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data_2: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (IntArray.seg data_2 0 ((Zlength (output_l_2)) + 1 ) (app (output_l_2) ((cons (max_level) (nil)))) )
  **  (IntArray.undef_missing_i data_2 output_size_2 (Zlength (output_l_2)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (output_size_2 + 1 ))
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= len) ” 
  &&  “ (problem_6_spec l output_l ) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
.

Definition p006_parse_nested_parens_return_wit_2 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (out: Z) (data_2: Z) ,
  “ (i >= len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size_2 < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg data_2 (Zlength (output_l_2)) len )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= len) ” 
  &&  “ (problem_6_spec l output_l ) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
.

Definition p006_parse_nested_parens_partial_solve_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p006_parse_nested_parens_partial_solve_wit_2_pure := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_2_aux := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p006_parse_nested_parens_partial_solve_wit_2 := p006_parse_nested_parens_partial_solve_wit_2_pure -> p006_parse_nested_parens_partial_solve_wit_2_aux.

Definition p006_parse_nested_parens_partial_solve_wit_3_pure := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (retval >= 0) ” 
  &&  “ (retval < INT_MAX) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_3_aux := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (retval >= 0) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p006_parse_nested_parens_partial_solve_wit_3 := p006_parse_nested_parens_partial_solve_wit_3_pure -> p006_parse_nested_parens_partial_solve_wit_3_aux.

Definition p006_parse_nested_parens_partial_solve_wit_4 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((paren_string_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_partial_solve_wit_5 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
.

Definition p006_parse_nested_parens_partial_solve_wit_6 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((paren_string_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_partial_solve_wit_7 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (out: Z) (data: Z) ,
  “ (i >= len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data (Zlength (output_l)) len )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ ((Zlength ((app (l) ((cons (0) (nil)))))) = (len + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((in_group <> 0) -> (output_size < i)) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i data output_size (Zlength (output_l)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength (output_l)) output_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p006_parse_nested_parens_safety_wit_1 : p006_parse_nested_parens_safety_wit_1.
Axiom proof_of_p006_parse_nested_parens_safety_wit_2 : p006_parse_nested_parens_safety_wit_2.
Axiom proof_of_p006_parse_nested_parens_safety_wit_3 : p006_parse_nested_parens_safety_wit_3.
Axiom proof_of_p006_parse_nested_parens_safety_wit_4 : p006_parse_nested_parens_safety_wit_4.
Axiom proof_of_p006_parse_nested_parens_safety_wit_5 : p006_parse_nested_parens_safety_wit_5.
Axiom proof_of_p006_parse_nested_parens_safety_wit_6 : p006_parse_nested_parens_safety_wit_6.
Axiom proof_of_p006_parse_nested_parens_safety_wit_7 : p006_parse_nested_parens_safety_wit_7.
Axiom proof_of_p006_parse_nested_parens_safety_wit_8 : p006_parse_nested_parens_safety_wit_8.
Axiom proof_of_p006_parse_nested_parens_safety_wit_9 : p006_parse_nested_parens_safety_wit_9.
Axiom proof_of_p006_parse_nested_parens_safety_wit_10 : p006_parse_nested_parens_safety_wit_10.
Axiom proof_of_p006_parse_nested_parens_safety_wit_11 : p006_parse_nested_parens_safety_wit_11.
Axiom proof_of_p006_parse_nested_parens_safety_wit_12 : p006_parse_nested_parens_safety_wit_12.
Axiom proof_of_p006_parse_nested_parens_safety_wit_13 : p006_parse_nested_parens_safety_wit_13.
Axiom proof_of_p006_parse_nested_parens_safety_wit_14 : p006_parse_nested_parens_safety_wit_14.
Axiom proof_of_p006_parse_nested_parens_safety_wit_15 : p006_parse_nested_parens_safety_wit_15.
Axiom proof_of_p006_parse_nested_parens_safety_wit_16 : p006_parse_nested_parens_safety_wit_16.
Axiom proof_of_p006_parse_nested_parens_safety_wit_17 : p006_parse_nested_parens_safety_wit_17.
Axiom proof_of_p006_parse_nested_parens_safety_wit_18 : p006_parse_nested_parens_safety_wit_18.
Axiom proof_of_p006_parse_nested_parens_safety_wit_19 : p006_parse_nested_parens_safety_wit_19.
Axiom proof_of_p006_parse_nested_parens_safety_wit_20 : p006_parse_nested_parens_safety_wit_20.
Axiom proof_of_p006_parse_nested_parens_safety_wit_21 : p006_parse_nested_parens_safety_wit_21.
Axiom proof_of_p006_parse_nested_parens_safety_wit_22 : p006_parse_nested_parens_safety_wit_22.
Axiom proof_of_p006_parse_nested_parens_safety_wit_23 : p006_parse_nested_parens_safety_wit_23.
Axiom proof_of_p006_parse_nested_parens_safety_wit_24 : p006_parse_nested_parens_safety_wit_24.
Axiom proof_of_p006_parse_nested_parens_safety_wit_25 : p006_parse_nested_parens_safety_wit_25.
Axiom proof_of_p006_parse_nested_parens_safety_wit_26 : p006_parse_nested_parens_safety_wit_26.
Axiom proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_2 : p006_parse_nested_parens_entail_wit_2_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_3 : p006_parse_nested_parens_entail_wit_2_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_4 : p006_parse_nested_parens_entail_wit_2_4.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_5 : p006_parse_nested_parens_entail_wit_2_5.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_6 : p006_parse_nested_parens_entail_wit_2_6.
Axiom proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Axiom proof_of_p006_parse_nested_parens_return_wit_2 : p006_parse_nested_parens_return_wit_2.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_1 : p006_parse_nested_parens_partial_solve_wit_1.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_2_pure : p006_parse_nested_parens_partial_solve_wit_2_pure.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_2 : p006_parse_nested_parens_partial_solve_wit_2.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_3_pure : p006_parse_nested_parens_partial_solve_wit_3_pure.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_3 : p006_parse_nested_parens_partial_solve_wit_3.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_4 : p006_parse_nested_parens_partial_solve_wit_4.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_5 : p006_parse_nested_parens_partial_solve_wit_5.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_6 : p006_parse_nested_parens_partial_solve_wit_6.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_7 : p006_parse_nested_parens_partial_solve_wit_7.

End VC_Correct.
