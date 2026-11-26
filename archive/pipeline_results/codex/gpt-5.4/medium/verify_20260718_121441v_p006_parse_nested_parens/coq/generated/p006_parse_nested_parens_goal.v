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
Require Import p006_parse_nested_parens.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p006_parse_nested_parens -----*)

Definition p006_parse_nested_parens_safety_wit_1 := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (s)) = len)) (PreH4 : (out <> 0)) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_2 := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (s)) = len)) (PreH6 : (out <> 0)) ,
  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval len )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_3 := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (s)) = len)) (PreH6 : (out <> 0)) ,
  ((( &( "max_level" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval len )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_4 := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (s)) = len)) (PreH6 : (out <> 0)) ,
  ((( &( "in_group" ) )) # Int  |->_)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval len )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_5 := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (s)) = len)) (PreH6 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full retval len )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_6 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 1)) (PreH12 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH13 : (current_group <> (@nil Z))) (PreH14 : (level = (final_level (current_group)))) (PreH15 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_7 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_8 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) (PreH17 : (in_group = 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_9 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH16 : (in_group <> 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_10 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (((Zlength (out_prefix)) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Zlength (out_prefix)) + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_11 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_12 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> ((Zlength (out_prefix)) + 1 ))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_13 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> ((Zlength (out_prefix)) + 1 ))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_14 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> ((Zlength (out_prefix)) + 1 ))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_15 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_16 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_17 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_18 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_19 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
) \/
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
).

Definition p006_parse_nested_parens_safety_wit_19_split_goal_1 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((level + 1 ) <= INT_MAX) ”
.

Definition p006_parse_nested_parens_safety_wit_19_split_goal_2 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_20 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_21 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 0)) (PreH14 : (level = 0)) (PreH15 : (max_level = 0)) (PreH16 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_22 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 0)) (PreH14 : (level = 0)) (PreH15 : (max_level = 0)) (PreH16 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_23 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_24 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_25 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 0)) (PreH14 : (level = 0)) (PreH15 : (max_level = 0)) (PreH16 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_26 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_27 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH16 : (current_group <> (@nil Z))) (PreH17 : (level = (final_level (current_group)))) (PreH18 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_28 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH16 : (current_group <> (@nil Z))) (PreH17 : (level = (final_level (current_group)))) (PreH18 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_29 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix)))) (PreH10 : ((Zlength (out_prefix)) <= i)) (PreH11 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH15 : (current_group <> (@nil Z))) (PreH16 : (level = (final_level (current_group)))) (PreH17 : (max_level = (group_depth (current_group)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> ((Zlength (out_prefix)) + 1 ))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_30 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH16 : (in_group = 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_31 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH16 : (current_group <> (@nil Z))) (PreH17 : (level = (final_level (current_group)))) (PreH18 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_32 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_33 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH16 : (current_group <> (@nil Z))) (PreH17 : (level = (final_level (current_group)))) (PreH18 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_34 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH16 : (current_group <> (@nil Z))) (PreH17 : (level = (final_level (current_group)))) (PreH18 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_35 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH16 : (current_group <> (@nil Z))) (PreH17 : (level = (final_level (current_group)))) (PreH18 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_36 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix)))) (PreH11 : ((Zlength (out_prefix)) <= i)) (PreH12 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_37 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 1)) (PreH12 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH13 : (current_group <> (@nil Z))) (PreH14 : (level = (final_level (current_group)))) (PreH15 : (max_level = (group_depth (current_group)))) (PreH16 : (in_group = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_38 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH15 : (in_group <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_39 := 
forall (paren_string_pre: Z) (s: (@list Z)) (out_prefix: (@list Z)) (groups_done: (@list (@list Z))) (current_group: (@list Z)) (len: Z) (max_level: Z) (out: Z) (data: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= (Zlength (out_prefix)))) (PreH3 : ((Zlength (out_prefix)) < len)) (PreH4 : ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH5 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH7 : (current_group <> (@nil Z))) (PreH8 : (max_level = (group_depth (current_group)))) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (((Zlength (out_prefix)) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Zlength (out_prefix)) + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_40 := 
forall (paren_string_pre: Z) (s: (@list Z)) (out_prefix: (@list Z)) (groups_done: (@list (@list Z))) (current_group: (@list Z)) (len: Z) (max_level: Z) (out: Z) (data: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= (Zlength (out_prefix)))) (PreH3 : ((Zlength (out_prefix)) < len)) (PreH4 : ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH5 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH7 : (current_group <> (@nil Z))) (PreH8 : (max_level = (group_depth (current_group)))) ,
  (IntArray.seg data 0 ((Zlength (out_prefix)) + 1 ) (app (out_prefix) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_entail_wit_1 := 
forall (paren_string_pre: Z) (n: Z) (s: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((Zlength (s)) = n)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((((Znth (k) (s) (0)) = 32) \/ ((Znth (k) (s) (0)) = 40)) \/ ((Znth (k) (s) (0)) = 41)))) (PreH7 : (ValidNestedParensInput s )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_entail_wit_2 := 
(
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval = n)) (PreH2 : (out <> 0)) ,
  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
|--
  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ ((Zlength (s)) = retval) ” 
  &&  “ (out <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string (retval + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (retval = n)) (PreH3 : (out <> 0)) ,
  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (s)) = retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ”
  &&  (CharArray.full paren_string (retval + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
).

Definition p006_parse_nested_parens_entail_wit_2_split_goal_1 := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (retval = n)) (PreH3 : (out <> 0)) ,
  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (s)) = retval) ”
.

Definition p006_parse_nested_parens_entail_wit_2_split_goal_2 := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (retval = n)) (PreH3 : (out <> 0)) ,
  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (retval < INT_MAX) ”
.

Definition p006_parse_nested_parens_entail_wit_2_split_goal_3 := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (retval = n)) (PreH3 : (out <> 0)) ,
  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= retval) ”
.

Definition p006_parse_nested_parens_entail_wit_2_split_goal_spatial := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (retval = n)) (PreH3 : (out <> 0)) ,
  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full paren_string (retval + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_entail_wit_3 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (s)) = len)) (PreH6 : (out <> 0)) ,
  (IntArray.undef_full retval len )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= 0) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (0) (s))))) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  (IntArray.seg retval 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg retval (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (paren_string_pre: Z) (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (s)) = len)) (PreH6 : (out <> 0)) ,
  (IntArray.undef_full retval len )
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (paren_string = paren_string_pre) ” 
  &&  “ (0 = (Zlength (out_prefix))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= 0) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength ((split_groups ((sublist (0) (0) (s))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength ((split_groups ((sublist (0) (0) (s)))))))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) ((split_groups ((sublist (0) (0) (s))))) ((@nil Z))))))) ”
  &&  (IntArray.seg retval 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg retval (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
).

Definition p006_parse_nested_parens_entail_wit_4_1 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix_2)))) (PreH9 : ((Zlength (out_prefix_2)) <= i)) (PreH10 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) (PreH17 : (in_group = 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (i) (s))))) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_entail_wit_4_2 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH16 : (in_group = 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
|--
  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (i) (s))))) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_entail_wit_5_1 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) (PreH17 : (in_group <> 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
|--
  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_entail_wit_5_2 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix_2)))) (PreH9 : ((Zlength (out_prefix_2)) <= i)) (PreH10 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) (PreH16 : (in_group <> 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_entail_wit_6_1 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix_2)))) (PreH10 : ((Zlength (out_prefix_2)) <= i)) (PreH11 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH15 : (current_group_2 <> (@nil Z))) (PreH16 : (level = (final_level (current_group_2)))) (PreH17 : (max_level = (group_depth (current_group_2)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix_2)) + 1 ) (app (out_prefix_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix_2)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> ((Zlength (out_prefix_2)) + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
|--
  EX (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) ((i + 1 )) (s))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (0 <= i)) (PreH5 : (i <= len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= (Zlength (out_prefix_2)))) (PreH10 : ((Zlength (out_prefix_2)) <= i)) (PreH11 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH13 : (in_group = 1)) (PreH14 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH15 : (current_group_2 <> (@nil Z))) (PreH16 : (level = (final_level (current_group_2)))) (PreH17 : (max_level = (group_depth (current_group_2)))) (PreH18 : (in_group <> 0)) ,
  (IntArray.seg data 0 ((Zlength (out_prefix_2)) + 1 ) (app (out_prefix_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix_2)) + 1 ) len )
|--
  EX (out_prefix: (@list Z)) ,
  “ (((Zlength (out_prefix_2)) + 1 ) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength ((split_groups ((sublist (0) ((i + 1 )) (s))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength ((split_groups ((sublist (0) ((i + 1 )) (s)))))))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) ((split_groups ((sublist (0) ((i + 1 )) (s))))) ((@nil Z))))))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_2 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix_2)))) (PreH9 : ((Zlength (out_prefix_2)) <= i)) (PreH10 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) (PreH16 : (in_group = 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) ((i + 1 )) (s))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix_2)))) (PreH9 : ((Zlength (out_prefix_2)) <= i)) (PreH10 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) (PreH16 : (in_group = 0)) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength ((split_groups ((sublist (0) ((i + 1 )) (s))))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength ((split_groups ((sublist (0) ((i + 1 )) (s)))))))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) ((split_groups ((sublist (0) ((i + 1 )) (s))))) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_3 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level + 1 ) = (final_level (current_group))) ” 
  &&  “ ((level + 1 ) = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level + 1 ) = (final_level (current_group))) ” 
  &&  “ ((level + 1 ) = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_4 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level + 1 ) = (final_level (current_group))) ” 
  &&  “ ((level + 1 ) = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level + 1 ) = (final_level (current_group))) ” 
  &&  “ ((level + 1 ) = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_5 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level + 1 ) = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level + 1 ) = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_6 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level - 1 ) = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ ((level - 1 ) = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_7 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 1)) (PreH15 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH16 : (current_group_2 <> (@nil Z))) (PreH17 : (level = (final_level (current_group_2)))) (PreH18 : (max_level = (group_depth (current_group_2)))) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_6_8 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= (Zlength (out_prefix_2)))) (PreH11 : ((Zlength (out_prefix_2)) <= i)) (PreH12 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH14 : (in_group = 0)) (PreH15 : (level = 0)) (PreH16 : (max_level = 0)) (PreH17 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) ,
  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ ((split_groups ((sublist (0) ((i + 1 )) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_7_1 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix_2)))) (PreH8 : ((Zlength (out_prefix_2)) <= i)) (PreH9 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH11 : (in_group = 1)) (PreH12 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group) ((@nil (@list Z)))))))) (PreH13 : (current_group <> (@nil Z))) (PreH14 : (level = (final_level (current_group)))) (PreH15 : (max_level = (group_depth (current_group)))) (PreH16 : (in_group = 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (i) (s))))) ” 
  &&  “ (in_group = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_entail_wit_7_2 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH15 : (in_group = 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (i) (s))))) ” 
  &&  “ (in_group = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_entail_wit_8_1 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 1)) (PreH12 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH13 : (current_group <> (@nil Z))) (PreH14 : (level = (final_level (current_group)))) (PreH15 : (max_level = (group_depth (current_group)))) (PreH16 : (in_group <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ” 
  &&  “ (in_group <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_entail_wit_8_2 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix_2)))) (PreH8 : ((Zlength (out_prefix_2)) <= i)) (PreH9 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done_2)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done_2) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done_2 = (split_groups ((sublist (0) (i) (s)))))) (PreH15 : (in_group <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (current_group: (@list Z))  (groups_done: (@list (@list Z)))  (out_prefix: (@list Z)) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ” 
  &&  “ (in_group <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_entail_wit_9 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix_2)))) (PreH8 : ((Zlength (out_prefix_2)) <= i)) (PreH9 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (groups_done_2)))) -> ((Znth (k_2) (out_prefix_2) (0)) = (group_depth ((Znth (k_2) (groups_done_2) ((@nil Z)))))))) (PreH11 : (in_group = 1)) (PreH12 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH13 : (current_group_2 <> (@nil Z))) (PreH14 : (level = (final_level (current_group_2)))) (PreH15 : (max_level = (group_depth (current_group_2)))) (PreH16 : (in_group <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  EX (groups_done: (@list (@list Z)))  (current_group: (@list Z))  (out_prefix: (@list Z)) ,
  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) < len) ” 
  &&  “ ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group_2: (@list Z)) (in_group: Z) (data: Z) (groups_done_2: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (level <= INT_MAX)) (PreH2 : (in_group <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (level >= INT_MIN)) (PreH5 : (in_group >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (i >= len)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (0 <= (Zlength (out_prefix_2)))) (PreH14 : ((Zlength (out_prefix_2)) <= i)) (PreH15 : ((Zlength (out_prefix_2)) = (Zlength (groups_done_2)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (groups_done_2)))) -> ((Znth (k_2) (out_prefix_2) (0)) = (group_depth ((Znth (k_2) (groups_done_2) ((@nil Z)))))))) (PreH17 : (in_group = 1)) (PreH18 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done_2) ((cons (current_group_2) ((@nil (@list Z)))))))) (PreH19 : (current_group_2 <> (@nil Z))) (PreH20 : (level = (final_level (current_group_2)))) (PreH21 : (max_level = (group_depth (current_group_2)))) (PreH22 : (in_group <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  EX (groups_done: (@list (@list Z)))  (current_group: (@list Z))  (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) < len) ” 
  &&  “ ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_10_1 := 
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix_2)))) (PreH8 : ((Zlength (out_prefix_2)) <= i)) (PreH9 : ((Zlength (out_prefix_2)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH15 : (in_group = 0)) ,
  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix_2)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (i = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= level) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix_2: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix_2)))) (PreH8 : ((Zlength (out_prefix_2)) <= i)) (PreH9 : ((Zlength (out_prefix_2)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) (PreH15 : (in_group = 0)) ,
  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (IntArray.seg data 0 (Zlength (out_prefix_2)) out_prefix_2 )
  **  (IntArray.undef_seg data (Zlength (out_prefix_2)) len )
|--
  EX (out_prefix: (@list Z)) ,
  “ ((Zlength (out_prefix_2)) = (Zlength (out_prefix))) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= level) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ”
  &&  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
).

Definition p006_parse_nested_parens_entail_wit_10_2 := 
forall (paren_string_pre: Z) (s: (@list Z)) (out_prefix_2: (@list Z)) (groups_done: (@list (@list Z))) (current_group: (@list Z)) (len: Z) (max_level: Z) (out: Z) (data: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= (Zlength (out_prefix_2)))) (PreH3 : ((Zlength (out_prefix_2)) < len)) (PreH4 : ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH5 : ((Zlength (out_prefix_2)) = (Zlength (groups_done)))) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix_2) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH7 : (current_group <> (@nil Z))) (PreH8 : (max_level = (group_depth (current_group)))) ,
  (IntArray.seg data 0 ((Zlength (out_prefix_2)) + 1 ) (app (out_prefix_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((Zlength (out_prefix_2)) + 1 ) len )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> ((Zlength (out_prefix_2)) + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  (EX (out_prefix: (@list Z))  (in_group: Z)  (level: Z)  (i: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= level) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) ))
  ||
  (EX (out_prefix: (@list Z))  (in_group_2: Z)  (level_2: Z)  (i_2: Z) ,
  “ (i_2 = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= level_2) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (in_group_2 = 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  ((( &( "in_group" ) )) # Int  |-> in_group_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) ))
.

Definition p006_parse_nested_parens_return_wit_1 := 
(
forall (paren_string_pre: Z) (n: Z) (s: (@list Z)) (out_prefix: (@list Z)) (i: Z) (len: Z) (level: Z) (max_level: Z) (in_group: Z) (out_2: Z) (data_2: Z) (PreH1 : (i = len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= level)) (PreH5 : (0 <= max_level)) (PreH6 : (in_group = 1)) (PreH7 : (0 <= (Zlength (out_prefix)))) ,
  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  (IntArray.seg data_2 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data_2 (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (data: Z)  (suffix: (@list Z))  (out: (@list Z)) ,
  “ (ParseNestedParensSpec s out ) ” 
  &&  “ (0 <= (Zlength (out))) ” 
  &&  “ ((Zlength (out)) <= n) ” 
  &&  “ ((Zlength (suffix)) = (n - (Zlength (out)) )) ” 
  &&  “ (out_2 <> 0) ”
  &&  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out)))
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.full data n (app (out) (suffix)) )
  **  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (paren_string_pre: Z) (n: Z) (s: (@list Z)) (out_prefix: (@list Z)) (i: Z) (len: Z) (level: Z) (max_level: Z) (in_group: Z) (out_2: Z) (data_2: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i = len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (0 <= level)) (PreH6 : (0 <= max_level)) (PreH7 : (in_group = 1)) (PreH8 : (0 <= (Zlength (out_prefix)))) ,
  (IntArray.seg data_2 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data_2 (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (suffix: (@list Z))  (out: (@list Z)) ,
  “ ((Zlength (out_prefix)) = (Zlength (out))) ” 
  &&  “ (ParseNestedParensSpec s out ) ” 
  &&  “ (0 <= (Zlength (out))) ” 
  &&  “ ((Zlength (out)) <= n) ” 
  &&  “ ((Zlength (suffix)) = (n - (Zlength (out)) )) ” 
  &&  “ (out_2 <> 0) ”
  &&  (IntArray.full data_2 n (app (out) (suffix)) )
  **  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
).

Definition p006_parse_nested_parens_return_wit_2 := 
(
forall (paren_string_pre: Z) (n: Z) (s: (@list Z)) (out_prefix: (@list Z)) (i: Z) (len: Z) (level: Z) (max_level: Z) (in_group: Z) (out_2: Z) (data_2: Z) (PreH1 : (i = len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= level)) (PreH5 : (0 <= max_level)) (PreH6 : (in_group = 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) ,
  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  (IntArray.seg data_2 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data_2 (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (data: Z)  (suffix: (@list Z))  (out: (@list Z)) ,
  “ (ParseNestedParensSpec s out ) ” 
  &&  “ (0 <= (Zlength (out))) ” 
  &&  “ ((Zlength (out)) <= n) ” 
  &&  “ ((Zlength (suffix)) = (n - (Zlength (out)) )) ” 
  &&  “ (out_2 <> 0) ”
  &&  ((&((out_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out)))
  **  ((&((out_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.full data n (app (out) (suffix)) )
  **  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
) \/
(
forall (paren_string_pre: Z) (n: Z) (s: (@list Z)) (out_prefix: (@list Z)) (i: Z) (len: Z) (level: Z) (max_level: Z) (in_group: Z) (out_2: Z) (data_2: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i = len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (0 <= level)) (PreH6 : (0 <= max_level)) (PreH7 : (in_group = 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) ,
  (IntArray.seg data_2 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data_2 (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  EX (suffix: (@list Z))  (out: (@list Z)) ,
  “ ((Zlength (out_prefix)) = (Zlength (out))) ” 
  &&  “ (ParseNestedParensSpec s out ) ” 
  &&  “ (0 <= (Zlength (out))) ” 
  &&  “ ((Zlength (out)) <= n) ” 
  &&  “ ((Zlength (suffix)) = (n - (Zlength (out)) )) ” 
  &&  “ (out_2 <> 0) ”
  &&  (IntArray.full data_2 n (app (out) (suffix)) )
  **  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
).

Definition p006_parse_nested_parens_partial_solve_wit_1 := 
forall (paren_string_pre: Z) (n: Z) (s: (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : ((Zlength (s)) = n)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((((Znth (k) (s) (0)) = 32) \/ ((Znth (k) (s) (0)) = 40)) \/ ((Znth (k) (s) (0)) = 41)))) (PreH5 : (ValidNestedParensInput s )) ,
  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (s)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((((Znth (k) (s) (0)) = 32) \/ ((Znth (k) (s) (0)) = 40)) \/ ((Znth (k) (s) (0)) = 41))) ” 
  &&  “ (ValidNestedParensInput s ) ”
  &&  (CharArray.full paren_string_pre (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_partial_solve_wit_2_pure := 
(
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (PreH1 : (out <> 0)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (s)) = n) ” 
  &&  “ (0 <= n) ”
) \/
(
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (out <> 0)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ ((Zlength (s)) = n) ”
).

Definition p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_1 := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (out <> 0)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_2 := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (PreH1 : (0 <= (n + 1 ))) (PreH2 : (out <> 0)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (s)) = n) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_2_aux := 
forall (n: Z) (s: (@list Z)) (out: Z) (paren_string: Z) (PreH1 : (out <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (s)) = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p006_parse_nested_parens_partial_solve_wit_2 := p006_parse_nested_parens_partial_solve_wit_2_pure -> p006_parse_nested_parens_partial_solve_wit_2_aux.

Definition p006_parse_nested_parens_partial_solve_wit_3_pure := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (s)) = len)) (PreH4 : (out <> 0)) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (len >= 0) ” 
  &&  “ (len < INT_MAX) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_3_aux := 
forall (s: (@list Z)) (len: Z) (out: Z) (paren_string: Z) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (s)) = len)) (PreH4 : (out <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (len >= 0) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (s)) = len) ” 
  &&  “ (out <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full paren_string (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_partial_solve_wit_3 := p006_parse_nested_parens_partial_solve_wit_3_pure -> p006_parse_nested_parens_partial_solve_wit_3_aux.

Definition p006_parse_nested_parens_partial_solve_wit_4 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 1)) (PreH12 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH13 : (current_group <> (@nil Z))) (PreH14 : (level = (final_level (current_group)))) (PreH15 : (max_level = (group_depth (current_group)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (((paren_string_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (s) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i paren_string_pre i 0 (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_partial_solve_wit_5 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= i)) (PreH3 : (i <= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (0 <= (Zlength (out_prefix)))) (PreH8 : ((Zlength (out_prefix)) <= i)) (PreH9 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH11 : (in_group = 0)) (PreH12 : (level = 0)) (PreH13 : (max_level = 0)) (PreH14 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (i) (s))))) ”
  &&  (((paren_string_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (s) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i paren_string_pre i 0 (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_partial_solve_wit_6 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) (PreH17 : (in_group <> 0)) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ” 
  &&  “ (in_group <> 0) ”
  &&  (((data + ((Zlength (out_prefix)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
.

Definition p006_parse_nested_parens_partial_solve_wit_7 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (current_group: (@list Z)) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 1)) (PreH13 : ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH14 : (current_group <> (@nil Z))) (PreH15 : (level = (final_level (current_group)))) (PreH16 : (max_level = (group_depth (current_group)))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
|--
  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ ((split_groups ((sublist (0) (i) (s)))) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (level = (final_level (current_group))) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (((paren_string_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (s) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i paren_string_pre i 0 (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_partial_solve_wit_8 := 
forall (paren_string_pre: Z) (s: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (data: Z) (groups_done: (@list (@list Z))) (out_prefix: (@list Z)) (out: Z) (len: Z) (i: Z) (PreH1 : ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (0 <= i)) (PreH4 : (i <= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (0 <= (Zlength (out_prefix)))) (PreH9 : ((Zlength (out_prefix)) <= i)) (PreH10 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH12 : (in_group = 0)) (PreH13 : (level = 0)) (PreH14 : (max_level = 0)) (PreH15 : (groups_done = (split_groups ((sublist (0) (i) (s)))))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
|--
  “ ((Znth i (app (s) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) <= i) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (level = 0) ” 
  &&  “ (max_level = 0) ” 
  &&  “ (groups_done = (split_groups ((sublist (0) (i) (s))))) ”
  &&  (((paren_string_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (s) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i paren_string_pre i 0 (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
.

Definition p006_parse_nested_parens_partial_solve_wit_9 := 
forall (paren_string_pre: Z) (s: (@list Z)) (out_prefix: (@list Z)) (groups_done: (@list (@list Z))) (current_group: (@list Z)) (len: Z) (max_level: Z) (out: Z) (data: Z) (PreH1 : (0 <= (Zlength (out_prefix)))) (PreH2 : ((Zlength (out_prefix)) < len)) (PreH3 : ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z)))))))) (PreH4 : ((Zlength (out_prefix)) = (Zlength (groups_done)))) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z)))))))) (PreH6 : (current_group <> (@nil Z))) (PreH7 : (max_level = (group_depth (current_group)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (IntArray.undef_seg data (Zlength (out_prefix)) len )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (Zlength (out_prefix))) ” 
  &&  “ ((Zlength (out_prefix)) < len) ” 
  &&  “ ((split_groups (s)) = (app (groups_done) ((cons (current_group) ((@nil (@list Z))))))) ” 
  &&  “ ((Zlength (out_prefix)) = (Zlength (groups_done))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (groups_done)))) -> ((Znth (k) (out_prefix) (0)) = (group_depth ((Znth (k) (groups_done) ((@nil Z))))))) ” 
  &&  “ (current_group <> (@nil Z)) ” 
  &&  “ (max_level = (group_depth (current_group))) ”
  &&  (((data + ((Zlength (out_prefix)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data ((Zlength (out_prefix)) + 1 ) len )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (out_prefix)))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  (IntArray.seg data 0 (Zlength (out_prefix)) out_prefix )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (s) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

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
Axiom proof_of_p006_parse_nested_parens_safety_wit_27 : p006_parse_nested_parens_safety_wit_27.
Axiom proof_of_p006_parse_nested_parens_safety_wit_28 : p006_parse_nested_parens_safety_wit_28.
Axiom proof_of_p006_parse_nested_parens_safety_wit_29 : p006_parse_nested_parens_safety_wit_29.
Axiom proof_of_p006_parse_nested_parens_safety_wit_30 : p006_parse_nested_parens_safety_wit_30.
Axiom proof_of_p006_parse_nested_parens_safety_wit_31 : p006_parse_nested_parens_safety_wit_31.
Axiom proof_of_p006_parse_nested_parens_safety_wit_32 : p006_parse_nested_parens_safety_wit_32.
Axiom proof_of_p006_parse_nested_parens_safety_wit_33 : p006_parse_nested_parens_safety_wit_33.
Axiom proof_of_p006_parse_nested_parens_safety_wit_34 : p006_parse_nested_parens_safety_wit_34.
Axiom proof_of_p006_parse_nested_parens_safety_wit_35 : p006_parse_nested_parens_safety_wit_35.
Axiom proof_of_p006_parse_nested_parens_safety_wit_36 : p006_parse_nested_parens_safety_wit_36.
Axiom proof_of_p006_parse_nested_parens_safety_wit_37 : p006_parse_nested_parens_safety_wit_37.
Axiom proof_of_p006_parse_nested_parens_safety_wit_38 : p006_parse_nested_parens_safety_wit_38.
Axiom proof_of_p006_parse_nested_parens_safety_wit_39 : p006_parse_nested_parens_safety_wit_39.
Axiom proof_of_p006_parse_nested_parens_safety_wit_40 : p006_parse_nested_parens_safety_wit_40.
Axiom proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2 : p006_parse_nested_parens_entail_wit_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_3 : p006_parse_nested_parens_entail_wit_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_1 : p006_parse_nested_parens_entail_wit_4_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_2 : p006_parse_nested_parens_entail_wit_4_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_5_1 : p006_parse_nested_parens_entail_wit_5_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_5_2 : p006_parse_nested_parens_entail_wit_5_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_1 : p006_parse_nested_parens_entail_wit_6_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_2 : p006_parse_nested_parens_entail_wit_6_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_3 : p006_parse_nested_parens_entail_wit_6_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_4 : p006_parse_nested_parens_entail_wit_6_4.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_5 : p006_parse_nested_parens_entail_wit_6_5.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_6 : p006_parse_nested_parens_entail_wit_6_6.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_7 : p006_parse_nested_parens_entail_wit_6_7.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_8 : p006_parse_nested_parens_entail_wit_6_8.
Axiom proof_of_p006_parse_nested_parens_entail_wit_7_1 : p006_parse_nested_parens_entail_wit_7_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_7_2 : p006_parse_nested_parens_entail_wit_7_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_8_1 : p006_parse_nested_parens_entail_wit_8_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_8_2 : p006_parse_nested_parens_entail_wit_8_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_9 : p006_parse_nested_parens_entail_wit_9.
Axiom proof_of_p006_parse_nested_parens_entail_wit_10_1 : p006_parse_nested_parens_entail_wit_10_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_10_2 : p006_parse_nested_parens_entail_wit_10_2.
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
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_8 : p006_parse_nested_parens_partial_solve_wit_8.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_9 : p006_parse_nested_parens_partial_solve_wit_9.

End VC_Correct.
