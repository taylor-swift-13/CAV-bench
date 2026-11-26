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
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (paren_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_2 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_3 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "max_level" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_4 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "in_group" ) )) # Int  |->_)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_5 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_6 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : ((output_size + in_group ) <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (output_l = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_8 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_9 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_10 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_11 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (output_size + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_12 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : ((output_size + in_group ) <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (output_l = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_13 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : ((output_size + in_group ) <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (output_l = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_14 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_15 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_16 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : ((output_size + in_group ) <= i)) (PreH17 : (output_size = (Zlength (output_l)))) (PreH18 : (output_l = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_17 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : ((output_size + in_group ) <= i)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (output_l = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_18 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= i)) (PreH17 : ((output_size + in_group ) <= i)) (PreH18 : (output_size = (Zlength (output_l)))) (PreH19 : (output_l = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_19 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= (i + 1 ))) (PreH13 : ((output_size + in_group ) <= (i + 1 ))) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (output_l = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_20 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : ((output_size + in_group ) <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (output_l = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_21 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : ((output_size + in_group ) <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (output_l = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_entail_wit_1 := 
(
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 0) ” 
  &&  “ ((output_size + 0 ) <= 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output (0) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group (0) (l))) ” 
  &&  “ (0 = (paren_prefix_level (0) (l))) ” 
  &&  “ (0 = (paren_prefix_max (0) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((-0) <= 0) ” 
  &&  “ (0 <= 0) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg retval_2 0 output_size output_l )
  **  (IntArray.undef_seg retval_2 output_size len )
) \/
(
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (paren_prefix_max (0) (l))) ” 
  &&  “ (0 = (paren_prefix_level (0) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group (0) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output (0) (l)))) + 0 ) <= 0) ” 
  &&  “ ((Zlength ((paren_prefix_output (0) (l)))) <= 0) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output (0) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 = (Zlength ((paren_prefix_output (0) (l))))) ” 
  &&  “ (0 = (Zlength ((paren_prefix_output (0) (l))))) ” 
  &&  “ (0 = (Zlength ((paren_prefix_output (0) (l))))) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (IntArray.seg retval_2 0 (Zlength ((paren_prefix_output (0) (l)))) (paren_prefix_output (0) (l)) )
  **  (IntArray.undef_seg retval_2 (Zlength ((paren_prefix_output (0) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_1_split_goal_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (paren_prefix_max (0) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_2 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (paren_prefix_level (0) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_3 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (paren_prefix_in_group (0) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_4 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((Zlength ((paren_prefix_output (0) (l)))) + 0 ) <= 0) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_5 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength ((paren_prefix_output (0) (l)))) <= 0) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_6 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (Zlength ((paren_prefix_output (0) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_7 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_8 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (Zlength ((paren_prefix_output (0) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_9 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (Zlength ((paren_prefix_output (0) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_10 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = (Zlength ((paren_prefix_output (0) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_1_split_goal_spatial := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_3: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (paren_string_pre = orig)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (IntArray.undef_full retval_2 retval_3 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (IntArray.seg retval_2 0 (Zlength ((paren_prefix_output (0) (l)))) (paren_prefix_output (0) (l)) )
  **  (IntArray.undef_seg retval_2 (Zlength ((paren_prefix_output (0) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_2_1 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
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
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + 0 ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= 0) ” 
  &&  “ (0 <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (0 = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 0 ) <= (i + 1 )) ” 
  &&  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (0 = (paren_prefix_max ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (0 = (paren_prefix_level ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 0 ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_10 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH3 : (i < len)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= output_size_2)) (PreH15 : (output_size_2 <= i)) (PreH16 : ((output_size_2 + in_group ) <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH19 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH20 : (level = (paren_prefix_level (i) (l)))) (PreH21 : (max_level = (paren_prefix_max (i) (l)))) (PreH22 : (0 <= in_group)) (PreH23 : (in_group <= 1)) (PreH24 : (0 <= max_level)) (PreH25 : (max_level <= i)) (PreH26 : ((-i) <= level)) (PreH27 : (level <= i)) (PreH28 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_2_2 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + in_group ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= level) ” 
  &&  “ (level <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 0 ) <= (i + 1 )) ” 
  &&  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (level = (paren_prefix_level ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 0 ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_10 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_2_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_2_3 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((level + 1 ) = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ” 
  &&  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((level + 1 ) = (paren_prefix_max ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_10 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_3_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) > max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_2_4 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ” 
  &&  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_10 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_4_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((level + 1 ) <= max_level)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_2_5 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ ((level - 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= (level - 1 )) ” 
  &&  “ ((level - 1 ) <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ ((level - 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ” 
  &&  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((level - 1 ) = (paren_prefix_level ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_10 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_5_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level > 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_2_6 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= level) ” 
  &&  “ (level <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ” 
  &&  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (level = (paren_prefix_level ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength ((paren_prefix_output ((i + 1 )) (l)))) + 1 ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_prefix_output ((i + 1 )) (l)))) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_10 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_prefix_output ((i + 1 )) (l))))) ”
.

Definition p006_parse_nested_parens_entail_wit_2_6_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (level <= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= len)) (PreH8 : ((len + 1 ) < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_6_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : ((output_size_2 + in_group ) <= i)) (PreH18 : (output_size_2 = (Zlength (output_l_2)))) (PreH19 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH20 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH21 : (level = (paren_prefix_level (i) (l)))) (PreH22 : (max_level = (paren_prefix_max (i) (l)))) (PreH23 : (0 <= in_group)) (PreH24 : (in_group <= 1)) (PreH25 : (0 <= max_level)) (PreH26 : (max_level <= i)) (PreH27 : ((-i) <= level)) (PreH28 : (level <= i)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_3 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ ((output_size + in_group ) <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ ((-(i + 1 )) <= level) ” 
  &&  “ (level <= (i + 1 )) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength (output_l_2)) + in_group ) <= (i + 1 )) ” 
  &&  “ ((Zlength (output_l_2)) <= (i + 1 )) ” 
  &&  “ (0 <= (Zlength (output_l_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
).

Definition p006_parse_nested_parens_entail_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (((Zlength (output_l_2)) + in_group ) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength (output_l_2)) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength (output_l_2))) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength (output_l_2))) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength (output_l_2))) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength (output_l_2))) ”
.

Definition p006_parse_nested_parens_entail_wit_3_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data: Z) (i: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i < len)) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= (i + 1 ))) (PreH13 : ((output_size_2 + in_group ) <= (i + 1 ))) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (output_l_2 = (paren_prefix_output ((i + 1 )) (l)))) (PreH16 : (in_group = (paren_prefix_in_group ((i + 1 )) (l)))) (PreH17 : (level = (paren_prefix_level ((i + 1 )) (l)))) (PreH18 : (max_level = (paren_prefix_max ((i + 1 )) (l)))) (PreH19 : (0 <= in_group)) (PreH20 : (in_group <= 1)) (PreH21 : (0 <= max_level)) (PreH22 : (max_level <= (i + 1 ))) (PreH23 : ((-(i + 1 )) <= level)) (PreH24 : (level <= (i + 1 ))) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_prefix_output ((i + 1 )) (l)))) (paren_prefix_output ((i + 1 )) (l)) )
  **  (IntArray.undef_seg data (Zlength ((paren_prefix_output ((i + 1 )) (l)))) len )
.

Definition p006_parse_nested_parens_entail_wit_4_1 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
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
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group = (paren_prefix_in_group (len) (l))) ” 
  &&  “ (level = (paren_prefix_level (len) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (len) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= len) ” 
  &&  “ (output_l = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) <= len) ” 
  &&  “ (0 <= (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ” 
  &&  “ (max_level = (paren_prefix_max (len) (l))) ” 
  &&  “ (level = (paren_prefix_level (len) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (len) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ” 
  &&  “ ((output_size_2 + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) len )
).

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) <= len) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (0 <= (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (max_level = (paren_prefix_max (len) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (level = (paren_prefix_level (len) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ (in_group = (paren_prefix_in_group (len) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  “ ((output_size_2 + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size_2)) (PreH14 : (output_size_2 <= i)) (PreH15 : ((output_size_2 + in_group ) <= i)) (PreH16 : (output_size_2 = (Zlength (output_l_2)))) (PreH17 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (IntArray.seg data 0 (output_size_2 + 1 ) (app (output_l_2) ((cons (max_level) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size_2 + 1 ) len )
|--
  (IntArray.seg data 0 (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) len )
.

Definition p006_parse_nested_parens_entail_wit_4_2 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  EX (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (in_group = (paren_prefix_in_group (len) (l))) ” 
  &&  “ (level = (paren_prefix_level (len) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (len) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= len) ” 
  &&  “ (output_l = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> len)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) <= len) ” 
  &&  “ (0 <= (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ” 
  &&  “ (max_level = (paren_prefix_max (len) (l))) ” 
  &&  “ (level = (paren_prefix_level (len) (l))) ” 
  &&  “ (0 = (paren_prefix_in_group (len) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_size_2 = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ” 
  &&  “ (output_size_2 = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
  &&  (IntArray.seg data 0 (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) len )
).

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ ((Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) <= len) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 <= (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (max_level = (paren_prefix_max (len) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (level = (paren_prefix_level (len) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (0 = (paren_prefix_in_group (len) (l))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_6 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_7 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_8 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_9 := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  “ (output_size_2 = (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))))) ”
.

Definition p006_parse_nested_parens_entail_wit_4_2_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l_2: (@list Z)) (in_group: Z) (output_size_2: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size_2)) (PreH13 : (output_size_2 <= i)) (PreH14 : ((output_size_2 + in_group ) <= i)) (PreH15 : (output_size_2 = (Zlength (output_l_2)))) (PreH16 : (output_l_2 = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group = 0)) ,
  (IntArray.seg data 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data output_size_2 len )
|--
  (IntArray.seg data 0 (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))) )
  **  (IntArray.undef_seg data (Zlength ((paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) len )
.

Definition p006_parse_nested_parens_return_wit_1 := 
(
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data_2: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (in_group = (paren_prefix_in_group (len) (l)))) (PreH10 : (level = (paren_prefix_level (len) (l)))) (PreH11 : (max_level = (paren_prefix_max (len) (l)))) (PreH12 : (0 <= in_group)) (PreH13 : (in_group <= 1)) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= len)) (PreH17 : (output_l_2 = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 len )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= len) ” 
  &&  “ (problem_6_spec l output_l ) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
) \/
(
forall (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (out: Z) (data_2: Z) (in_group: Z) (level: Z) (max_level: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= len)) (PreH4 : ((len + 1 ) < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_6_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (in_group = (paren_prefix_in_group (len) (l)))) (PreH10 : (level = (paren_prefix_level (len) (l)))) (PreH11 : (max_level = (paren_prefix_max (len) (l)))) (PreH12 : (0 <= in_group)) (PreH13 : (in_group <= 1)) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= len)) (PreH17 : (output_l_2 = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l)))))) ,
  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 len )
|--
  EX (output_l: (@list Z)) ,
  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= len) ” 
  &&  “ (problem_6_spec l output_l ) ”
  &&  (IntArray.seg data_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data_2 (Zlength (output_l)) len )
).

Definition p006_parse_nested_parens_partial_solve_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (PreH1 : (paren_string_pre = orig)) (PreH2 : (0 <= len)) (PreH3 : ((len + 1 ) < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_6_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p006_parse_nested_parens_partial_solve_wit_2_pure := 
(
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (paren_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (paren_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p006_parse_nested_parens_partial_solve_wit_2_pure_split_goal_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (paren_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_2_aux := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (paren_string_pre = orig)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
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
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
.

Definition p006_parse_nested_parens_partial_solve_wit_2 := p006_parse_nested_parens_partial_solve_wit_2_pure -> p006_parse_nested_parens_partial_solve_wit_2_aux.

Definition p006_parse_nested_parens_partial_solve_wit_3_pure := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (paren_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (retval >= 0) ” 
  &&  “ (retval < INT_MAX) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_3_aux := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (paren_string_pre = orig)) (PreH6 : (0 <= len)) (PreH7 : ((len + 1 ) < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_6_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p006_parse_nested_parens_partial_solve_wit_3 := p006_parse_nested_parens_partial_solve_wit_3_pure -> p006_parse_nested_parens_partial_solve_wit_3_aux.

Definition p006_parse_nested_parens_partial_solve_wit_4 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : ((output_size + in_group ) <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (output_l = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((output_size + in_group ) <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ ((-i) <= level) ” 
  &&  “ (level <= i) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
.

Definition p006_parse_nested_parens_partial_solve_wit_5 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : ((output_size + in_group ) <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (output_l = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) (PreH27 : (in_group <> 0)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((output_size + in_group ) <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ ((-i) <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (in_group <> 0) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) len )
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p006_parse_nested_parens_partial_solve_wit_6 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= len)) (PreH6 : ((len + 1 ) < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_6_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : ((output_size + in_group ) <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (output_l = (paren_prefix_output (i) (l)))) (PreH18 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH19 : (level = (paren_prefix_level (i) (l)))) (PreH20 : (max_level = (paren_prefix_max (i) (l)))) (PreH21 : (0 <= in_group)) (PreH22 : (in_group <= 1)) (PreH23 : (0 <= max_level)) (PreH24 : (max_level <= i)) (PreH25 : ((-i) <= level)) (PreH26 : (level <= i)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((output_size + in_group ) <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ ((-i) <= level) ” 
  &&  “ (level <= i) ”
  &&  (((orig + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i orig i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
.

Definition p006_parse_nested_parens_partial_solve_wit_7 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (max_level: Z) (level: Z) (output_l: (@list Z)) (in_group: Z) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= len)) (PreH5 : ((len + 1 ) < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_6_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : ((output_size + in_group ) <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (output_l = (paren_prefix_output (i) (l)))) (PreH17 : (in_group = (paren_prefix_in_group (i) (l)))) (PreH18 : (level = (paren_prefix_level (i) (l)))) (PreH19 : (max_level = (paren_prefix_max (i) (l)))) (PreH20 : (0 <= in_group)) (PreH21 : (in_group <= 1)) (PreH22 : (0 <= max_level)) (PreH23 : (max_level <= i)) (PreH24 : ((-i) <= level)) (PreH25 : (level <= i)) (PreH26 : (in_group <> 0)) ,
  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ ((output_size + in_group ) <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ ((-i) <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (in_group <> 0) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) len )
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
Axiom proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_2 : p006_parse_nested_parens_entail_wit_2_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_3 : p006_parse_nested_parens_entail_wit_2_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_4 : p006_parse_nested_parens_entail_wit_2_4.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_5 : p006_parse_nested_parens_entail_wit_2_5.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_6 : p006_parse_nested_parens_entail_wit_2_6.
Axiom proof_of_p006_parse_nested_parens_entail_wit_3 : p006_parse_nested_parens_entail_wit_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_1 : p006_parse_nested_parens_entail_wit_4_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_2 : p006_parse_nested_parens_entail_wit_4_2.
Axiom proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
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
