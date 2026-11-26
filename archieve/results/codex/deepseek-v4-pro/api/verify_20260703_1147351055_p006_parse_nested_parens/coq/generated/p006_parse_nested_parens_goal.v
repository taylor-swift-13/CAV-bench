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
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_7 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_8 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_9 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_10 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_11 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p006_parse_nested_parens_safety_wit_12 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_13 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_14 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_15 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_16 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ ((v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_17 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_18 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ ((v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_19 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_20 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_21 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_22 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_23 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_24 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_25 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_26 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_27 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_28 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_29 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_30 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_31 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_32 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_33 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p006_parse_nested_parens_safety_wit_34 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_35 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_36 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_37 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_38 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_39 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_40 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_41 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_42 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_43 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_44 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_45 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p006_parse_nested_parens_safety_wit_46 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_47 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_48 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_49 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_50 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_51 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_52 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_53 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_safety_wit_54 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_55 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_56 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_57 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_58 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_59 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_60 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_61 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_62 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_63 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_64 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_65 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_66 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_67 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_68 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_69 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "in_group" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_70 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_71 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_72 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_73 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_74 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_75 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ False ”
.

Definition p006_parse_nested_parens_safety_wit_76 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ ((v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition p006_parse_nested_parens_safety_wit_77 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string)
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p006_parse_nested_parens_entail_wit_1 := 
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
  &&  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= 0) ” 
  &&  “ (0 < retval_2) ”
  &&  (CharArray.full paren_string_pre (retval_2 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v retval_2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= 0) ” 
  &&  “ (v_4 < retval_2) ”
  &&  (CharArray.full paren_string_pre (retval_2 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 retval_2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= 0) ” 
  &&  “ (0 < retval_2) ”
  &&  (CharArray.full paren_string_pre (retval_2 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 retval_2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= 0) ” 
  &&  “ (v_8 < retval_2) ”
  &&  (CharArray.full paren_string_pre (retval_2 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 retval_2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_2_1 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  (“ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (EX (v_3: Z)  (v_4: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_2_2 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_3: Z) (v_4: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3)
|--
  (EX (v: Z)  (v_2: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (“ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_2_3 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_5: Z) (v_6: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_5 >= 0) ” 
  &&  “ (v_5 <= i) ” 
  &&  “ (v_5 < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_6)
  **  (IntArray.undef_full v_6 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_5)
|--
  (EX (v: Z)  (v_2: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (EX (v_3: Z)  (v_4: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_2_4 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_5: Z) (v_6: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_5 >= 0) ” 
  &&  “ (v_5 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_6)
  **  (IntArray.undef_full v_6 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_5)
|--
  (EX (v: Z)  (v_2: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (EX (v_3: Z)  (v_4: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_3_1 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_5: Z) (v_6: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_5 >= 0) ” 
  &&  “ (v_5 <= i) ” 
  &&  “ (v_5 < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_6)
  **  (IntArray.undef_full v_6 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_5)
|--
  (EX (v: Z)  (v_2: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (EX (v_3: Z)  (v_4: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_3_2 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_5: Z) (v_6: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_5 >= 0) ” 
  &&  “ (v_5 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_6)
  **  (IntArray.undef_full v_6 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_5)
|--
  (EX (v: Z)  (v_2: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (EX (v_3: Z)  (v_4: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_3_3 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  (“ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (EX (v_3: Z)  (v_4: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_3_4 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_3: Z) (v_4: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3)
|--
  (EX (v: Z)  (v_2: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v))
  ||
  (“ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3))
.

Definition p006_parse_nested_parens_entail_wit_4_1 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_10 + (v_9 * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_10 v_9 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v_9 + 1 ))
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_2 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_10 + (v_9 * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_10 v_9 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v_9 + 1 ))
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_3 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_4 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_5 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_6 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_7 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_8 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_9 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_10 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_11 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_12 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_13 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_14 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_15 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_16 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_17 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_18 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_19 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_4_20 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_9: Z) (v_10: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_9 >= 0) ” 
  &&  “ (v_9 <= i) ” 
  &&  “ (v_9 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_10)
  **  (IntArray.undef_full v_10 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_9)
|--
  (EX (v_2: Z)  (v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_2 >= 0) ” 
  &&  “ (v_2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  (IntArray.undef_full v n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_2))
  ||
  (EX (v_4: Z)  (v_3: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (v_4 >= 0) ” 
  &&  “ (v_4 <= (i + 1 )) ” 
  &&  “ (v_4 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_3)
  **  (IntArray.undef_full v_3 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_4))
  ||
  (EX (v_6: Z)  (v_5: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_6 >= 0) ” 
  &&  “ (v_6 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_5)
  **  (IntArray.undef_full v_5 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_6))
  ||
  (EX (v_8: Z)  (v_7: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (v_8 >= 0) ” 
  &&  “ (v_8 <= (i + 1 )) ” 
  &&  “ (v_8 < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_7)
  **  (IntArray.undef_full v_7 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_8))
.

Definition p006_parse_nested_parens_entail_wit_5_1 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_3: Z) (v_4: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (v_3 < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3)
|--
  EX (v: Z)  (v_2: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_entail_wit_5_2 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_entail_wit_6_1 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_entail_wit_6_2 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v_3: Z) (v_4: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v_3 >= 0) ” 
  &&  “ (v_3 <= i) ” 
  &&  “ (v_3 < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_4 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v_3)
|--
  EX (v: Z)  (v_2: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_return_wit_1 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |-> max_level)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (v + 1 ))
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
forall (orig: Z) (len: Z) (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group = 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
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
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_5 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_6 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_7 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_8 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_9 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_10 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_11 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 0) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_12 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_13 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (i < n) ”
  &&  (((paren_string + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i paren_string i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
.

Definition p006_parse_nested_parens_partial_solve_wit_14 := 
forall (l: (@list Z)) (in_group: Z) (max_level: Z) (level: Z) (i: Z) (v: Z) (v_2: Z) (out: Z) (paren_string: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v_2 n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level >= 0) ” 
  &&  “ (max_level >= 0) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (v >= 0) ” 
  &&  “ (v <= i) ” 
  &&  “ (v < n) ” 
  &&  “ (in_group <> 0) ”
  &&  (((v_2 + (v * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i v_2 v 0 n )
  **  (CharArray.full paren_string (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> v)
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
Axiom proof_of_p006_parse_nested_parens_safety_wit_41 : p006_parse_nested_parens_safety_wit_41.
Axiom proof_of_p006_parse_nested_parens_safety_wit_42 : p006_parse_nested_parens_safety_wit_42.
Axiom proof_of_p006_parse_nested_parens_safety_wit_43 : p006_parse_nested_parens_safety_wit_43.
Axiom proof_of_p006_parse_nested_parens_safety_wit_44 : p006_parse_nested_parens_safety_wit_44.
Axiom proof_of_p006_parse_nested_parens_safety_wit_45 : p006_parse_nested_parens_safety_wit_45.
Axiom proof_of_p006_parse_nested_parens_safety_wit_46 : p006_parse_nested_parens_safety_wit_46.
Axiom proof_of_p006_parse_nested_parens_safety_wit_47 : p006_parse_nested_parens_safety_wit_47.
Axiom proof_of_p006_parse_nested_parens_safety_wit_48 : p006_parse_nested_parens_safety_wit_48.
Axiom proof_of_p006_parse_nested_parens_safety_wit_49 : p006_parse_nested_parens_safety_wit_49.
Axiom proof_of_p006_parse_nested_parens_safety_wit_50 : p006_parse_nested_parens_safety_wit_50.
Axiom proof_of_p006_parse_nested_parens_safety_wit_51 : p006_parse_nested_parens_safety_wit_51.
Axiom proof_of_p006_parse_nested_parens_safety_wit_52 : p006_parse_nested_parens_safety_wit_52.
Axiom proof_of_p006_parse_nested_parens_safety_wit_53 : p006_parse_nested_parens_safety_wit_53.
Axiom proof_of_p006_parse_nested_parens_safety_wit_54 : p006_parse_nested_parens_safety_wit_54.
Axiom proof_of_p006_parse_nested_parens_safety_wit_55 : p006_parse_nested_parens_safety_wit_55.
Axiom proof_of_p006_parse_nested_parens_safety_wit_56 : p006_parse_nested_parens_safety_wit_56.
Axiom proof_of_p006_parse_nested_parens_safety_wit_57 : p006_parse_nested_parens_safety_wit_57.
Axiom proof_of_p006_parse_nested_parens_safety_wit_58 : p006_parse_nested_parens_safety_wit_58.
Axiom proof_of_p006_parse_nested_parens_safety_wit_59 : p006_parse_nested_parens_safety_wit_59.
Axiom proof_of_p006_parse_nested_parens_safety_wit_60 : p006_parse_nested_parens_safety_wit_60.
Axiom proof_of_p006_parse_nested_parens_safety_wit_61 : p006_parse_nested_parens_safety_wit_61.
Axiom proof_of_p006_parse_nested_parens_safety_wit_62 : p006_parse_nested_parens_safety_wit_62.
Axiom proof_of_p006_parse_nested_parens_safety_wit_63 : p006_parse_nested_parens_safety_wit_63.
Axiom proof_of_p006_parse_nested_parens_safety_wit_64 : p006_parse_nested_parens_safety_wit_64.
Axiom proof_of_p006_parse_nested_parens_safety_wit_65 : p006_parse_nested_parens_safety_wit_65.
Axiom proof_of_p006_parse_nested_parens_safety_wit_66 : p006_parse_nested_parens_safety_wit_66.
Axiom proof_of_p006_parse_nested_parens_safety_wit_67 : p006_parse_nested_parens_safety_wit_67.
Axiom proof_of_p006_parse_nested_parens_safety_wit_68 : p006_parse_nested_parens_safety_wit_68.
Axiom proof_of_p006_parse_nested_parens_safety_wit_69 : p006_parse_nested_parens_safety_wit_69.
Axiom proof_of_p006_parse_nested_parens_safety_wit_70 : p006_parse_nested_parens_safety_wit_70.
Axiom proof_of_p006_parse_nested_parens_safety_wit_71 : p006_parse_nested_parens_safety_wit_71.
Axiom proof_of_p006_parse_nested_parens_safety_wit_72 : p006_parse_nested_parens_safety_wit_72.
Axiom proof_of_p006_parse_nested_parens_safety_wit_73 : p006_parse_nested_parens_safety_wit_73.
Axiom proof_of_p006_parse_nested_parens_safety_wit_74 : p006_parse_nested_parens_safety_wit_74.
Axiom proof_of_p006_parse_nested_parens_safety_wit_75 : p006_parse_nested_parens_safety_wit_75.
Axiom proof_of_p006_parse_nested_parens_safety_wit_76 : p006_parse_nested_parens_safety_wit_76.
Axiom proof_of_p006_parse_nested_parens_safety_wit_77 : p006_parse_nested_parens_safety_wit_77.
Axiom proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_2 : p006_parse_nested_parens_entail_wit_2_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_3 : p006_parse_nested_parens_entail_wit_2_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2_4 : p006_parse_nested_parens_entail_wit_2_4.
Axiom proof_of_p006_parse_nested_parens_entail_wit_3_1 : p006_parse_nested_parens_entail_wit_3_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_3_2 : p006_parse_nested_parens_entail_wit_3_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_3_3 : p006_parse_nested_parens_entail_wit_3_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_3_4 : p006_parse_nested_parens_entail_wit_3_4.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_1 : p006_parse_nested_parens_entail_wit_4_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_2 : p006_parse_nested_parens_entail_wit_4_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_3 : p006_parse_nested_parens_entail_wit_4_3.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_4 : p006_parse_nested_parens_entail_wit_4_4.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_5 : p006_parse_nested_parens_entail_wit_4_5.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_6 : p006_parse_nested_parens_entail_wit_4_6.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_7 : p006_parse_nested_parens_entail_wit_4_7.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_8 : p006_parse_nested_parens_entail_wit_4_8.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_9 : p006_parse_nested_parens_entail_wit_4_9.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_10 : p006_parse_nested_parens_entail_wit_4_10.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_11 : p006_parse_nested_parens_entail_wit_4_11.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_12 : p006_parse_nested_parens_entail_wit_4_12.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_13 : p006_parse_nested_parens_entail_wit_4_13.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_14 : p006_parse_nested_parens_entail_wit_4_14.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_15 : p006_parse_nested_parens_entail_wit_4_15.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_16 : p006_parse_nested_parens_entail_wit_4_16.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_17 : p006_parse_nested_parens_entail_wit_4_17.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_18 : p006_parse_nested_parens_entail_wit_4_18.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_19 : p006_parse_nested_parens_entail_wit_4_19.
Axiom proof_of_p006_parse_nested_parens_entail_wit_4_20 : p006_parse_nested_parens_entail_wit_4_20.
Axiom proof_of_p006_parse_nested_parens_entail_wit_5_1 : p006_parse_nested_parens_entail_wit_5_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_5_2 : p006_parse_nested_parens_entail_wit_5_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_1 : p006_parse_nested_parens_entail_wit_6_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_6_2 : p006_parse_nested_parens_entail_wit_6_2.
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
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_10 : p006_parse_nested_parens_partial_solve_wit_10.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_11 : p006_parse_nested_parens_partial_solve_wit_11.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_12 : p006_parse_nested_parens_partial_solve_wit_12.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_13 : p006_parse_nested_parens_partial_solve_wit_13.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_14 : p006_parse_nested_parens_partial_solve_wit_14.

End VC_Correct.
