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
Require Import p163_generate_integers.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p163_generate_integers -----*)

Definition p163_generate_integers_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) ,
  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "capacity" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p163_generate_integers_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "capacity" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p163_generate_integers_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
|--
  “ False ”
.

Definition p163_generate_integers_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ False ”
.

Definition p163_generate_integers_safety_wit_10 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p163_generate_integers_safety_wit_11 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ (i < 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p163_generate_integers_safety_wit_12 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ (i < 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p163_generate_integers_safety_wit_13 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ (i < 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_14 := 
forall (b0: Z) (a0: Z) (output_l1: (@list Z)) (a: Z) (b: Z) (capacity: Z) (out: Z) (data: Z) (m: Z) (i: Z) (output_size: Z) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l1 ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l1))) ” 
  &&  “ (0 < (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= capacity) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p163_generate_integers_safety_wit_15 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p163_generate_integers_safety_wit_16 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ (i >= 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p163_generate_integers_safety_wit_17 := 
forall (b0: Z) (a0: Z) (output_l1: (@list Z)) (a: Z) (b: Z) (capacity: Z) (out: Z) (data: Z) (m: Z) (i: Z) (output_size: Z) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l1 ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l1))) ” 
  &&  “ (0 < (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= capacity) ”
  &&  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p163_generate_integers_entail_wit_1_1 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  (IntArray.undef_full retval_2 10 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (a_pre = (z_min (a0) (b0))) ” 
  &&  “ (b_pre = (z_max (a0) (b0))) ” 
  &&  “ (0 < a_pre) ” 
  &&  “ (a_pre <= b_pre) ” 
  &&  “ (b_pre < INT_MAX) ” 
  &&  “ (10 = 10) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (a_pre <= a_pre) ” 
  &&  “ (a_pre <= (b_pre + 1 )) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre < INT_MAX) ” 
  &&  “ (generate_prefix a_pre a_pre b_pre output_l ) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 10) ” 
  &&  “ ((a_pre <= 2) -> (0 = 0)) ” 
  &&  “ ((a_pre <= 4) -> (0 <= 1)) ” 
  &&  “ ((a_pre <= 6) -> (0 <= 2)) ” 
  &&  “ ((a_pre <= 8) -> (0 <= 3)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 10 )
.

Definition p163_generate_integers_entail_wit_1_2 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  (IntArray.undef_full retval_2 10 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (b_pre = (z_min (a0) (b0))) ” 
  &&  “ (a_pre = (z_max (a0) (b0))) ” 
  &&  “ (0 < b_pre) ” 
  &&  “ (b_pre <= a_pre) ” 
  &&  “ (a_pre < INT_MAX) ” 
  &&  “ (10 = 10) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre < INT_MAX) ” 
  &&  “ (b_pre <= b_pre) ” 
  &&  “ (b_pre <= (a_pre + 1 )) ” 
  &&  “ (0 <= b_pre) ” 
  &&  “ (b_pre < INT_MAX) ” 
  &&  “ (generate_prefix b_pre b_pre a_pre output_l ) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 10) ” 
  &&  “ ((b_pre <= 2) -> (0 = 0)) ” 
  &&  “ ((b_pre <= 4) -> (0 <= 1)) ” 
  &&  “ ((b_pre <= 6) -> (0 <= 2)) ” 
  &&  “ ((b_pre <= 8) -> (0 <= 3)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 10 )
.

Definition p163_generate_integers_entail_wit_2 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l_2: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (i < 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l_2 ) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ ((output_size + 1 ) <= capacity) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
.

Definition p163_generate_integers_entail_wit_3 := 
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (a: Z) (b: Z) (capacity: Z) (out: Z) (data: Z) (m: Z) (i: Z) (output_size: Z) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ ((output_size + 1 ) <= capacity) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
|--
  EX (output_l1: (@list Z)) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l1 ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l1))) ” 
  &&  “ (0 < (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= capacity) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
.

Definition p163_generate_integers_entail_wit_4_1 := 
forall (b0: Z) (a0: Z) (output_l1: (@list Z)) (a: Z) (b: Z) (capacity: Z) (out: Z) (data: Z) (m: Z) (i: Z) (output_size: Z) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l1 ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l1))) ” 
  &&  “ (0 < (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= capacity) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (b + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) < capacity) ” 
  &&  “ (((i + 1 ) <= 2) -> ((output_size + 1 ) = 0)) ” 
  &&  “ (((i + 1 ) <= 4) -> ((output_size + 1 ) <= 1)) ” 
  &&  “ (((i + 1 ) <= 6) -> ((output_size + 1 ) <= 2)) ” 
  &&  “ (((i + 1 ) <= 8) -> ((output_size + 1 ) <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) capacity )
.

Definition p163_generate_integers_entail_wit_4_2 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l_2: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ (i >= 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l_2 ) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (b + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ (((i + 1 ) <= 2) -> (output_size = 0)) ” 
  &&  “ (((i + 1 ) <= 4) -> (output_size <= 1)) ” 
  &&  “ (((i + 1 ) <= 6) -> (output_size <= 2)) ” 
  &&  “ (((i + 1 ) <= 8) -> (output_size <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
.

Definition p163_generate_integers_entail_wit_4_3 := 
forall (b0: Z) (a0: Z) (output_size: Z) (output_l_2: (@list Z)) (i: Z) (m: Z) (data: Z) (out: Z) (capacity: Z) (b: Z) (a: Z) ,
  “ ((i % ( 2 ) ) <> 0) ” 
  &&  “ (i < 10) ” 
  &&  “ (i <= b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l_2 ) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ ((i <= 2) -> (output_size = 0)) ” 
  &&  “ ((i <= 4) -> (output_size <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (b + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < capacity) ” 
  &&  “ (((i + 1 ) <= 2) -> (output_size = 0)) ” 
  &&  “ (((i + 1 ) <= 4) -> (output_size <= 1)) ” 
  &&  “ (((i + 1 ) <= 6) -> (output_size <= 2)) ” 
  &&  “ (((i + 1 ) <= 8) -> (output_size <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
.

Definition p163_generate_integers_return_wit_1 := 
forall (b0: Z) (a0: Z) (output_size_2: Z) (output_l_2: (@list Z)) (i: Z) (m: Z) (data_2: Z) (out: Z) (capacity_2: Z) (b: Z) (a: Z) ,
  “ (i > b) ” 
  &&  “ (a = (z_min (a0) (b0))) ” 
  &&  “ (b = (z_max (a0) (b0))) ” 
  &&  “ (0 < a) ” 
  &&  “ (a <= b) ” 
  &&  “ (b < INT_MAX) ” 
  &&  “ (capacity_2 = 10) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= (b + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (generate_prefix a i b output_l_2 ) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 < capacity_2) ” 
  &&  “ ((i <= 2) -> (output_size_2 = 0)) ” 
  &&  “ ((i <= 4) -> (output_size_2 <= 1)) ” 
  &&  “ ((i <= 6) -> (output_size_2 <= 2)) ” 
  &&  “ ((i <= 8) -> (output_size_2 <= 3)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 capacity_2 )
|--
  EX (output_l: (@list Z))  (capacity: Z)  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= capacity) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (problem_163_spec a0 b0 output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
.

Definition p163_generate_integers_partial_solve_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) ,
  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  emp
|--
  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  emp
.

Definition p163_generate_integers_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
|--
  “ (10 >= 0) ” 
  &&  “ (10 < INT_MAX) ”
.

Definition p163_generate_integers_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (10 >= 0) ” 
  &&  “ (10 < INT_MAX) ” 
  &&  “ (b_pre < a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p163_generate_integers_partial_solve_wit_2 := p163_generate_integers_partial_solve_wit_2_pure -> p163_generate_integers_partial_solve_wit_2_aux.

Definition p163_generate_integers_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (10 >= 0) ” 
  &&  “ (10 < INT_MAX) ”
.

Definition p163_generate_integers_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) ,
  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (10 >= 0) ” 
  &&  “ (10 < INT_MAX) ” 
  &&  “ (b_pre >= a_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (a_pre = a0) ” 
  &&  “ (b_pre = b0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p163_generate_integers_partial_solve_wit_3 := p163_generate_integers_partial_solve_wit_3_pure -> p163_generate_integers_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p163_generate_integers_safety_wit_1 : p163_generate_integers_safety_wit_1.
Axiom proof_of_p163_generate_integers_safety_wit_2 : p163_generate_integers_safety_wit_2.
Axiom proof_of_p163_generate_integers_safety_wit_3 : p163_generate_integers_safety_wit_3.
Axiom proof_of_p163_generate_integers_safety_wit_4 : p163_generate_integers_safety_wit_4.
Axiom proof_of_p163_generate_integers_safety_wit_5 : p163_generate_integers_safety_wit_5.
Axiom proof_of_p163_generate_integers_safety_wit_6 : p163_generate_integers_safety_wit_6.
Axiom proof_of_p163_generate_integers_safety_wit_7 : p163_generate_integers_safety_wit_7.
Axiom proof_of_p163_generate_integers_safety_wit_8 : p163_generate_integers_safety_wit_8.
Axiom proof_of_p163_generate_integers_safety_wit_9 : p163_generate_integers_safety_wit_9.
Axiom proof_of_p163_generate_integers_safety_wit_10 : p163_generate_integers_safety_wit_10.
Axiom proof_of_p163_generate_integers_safety_wit_11 : p163_generate_integers_safety_wit_11.
Axiom proof_of_p163_generate_integers_safety_wit_12 : p163_generate_integers_safety_wit_12.
Axiom proof_of_p163_generate_integers_safety_wit_13 : p163_generate_integers_safety_wit_13.
Axiom proof_of_p163_generate_integers_safety_wit_14 : p163_generate_integers_safety_wit_14.
Axiom proof_of_p163_generate_integers_safety_wit_15 : p163_generate_integers_safety_wit_15.
Axiom proof_of_p163_generate_integers_safety_wit_16 : p163_generate_integers_safety_wit_16.
Axiom proof_of_p163_generate_integers_safety_wit_17 : p163_generate_integers_safety_wit_17.
Axiom proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Axiom proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Axiom proof_of_p163_generate_integers_entail_wit_2 : p163_generate_integers_entail_wit_2.
Axiom proof_of_p163_generate_integers_entail_wit_3 : p163_generate_integers_entail_wit_3.
Axiom proof_of_p163_generate_integers_entail_wit_4_1 : p163_generate_integers_entail_wit_4_1.
Axiom proof_of_p163_generate_integers_entail_wit_4_2 : p163_generate_integers_entail_wit_4_2.
Axiom proof_of_p163_generate_integers_entail_wit_4_3 : p163_generate_integers_entail_wit_4_3.
Axiom proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Axiom proof_of_p163_generate_integers_partial_solve_wit_1 : p163_generate_integers_partial_solve_wit_1.
Axiom proof_of_p163_generate_integers_partial_solve_wit_2_pure : p163_generate_integers_partial_solve_wit_2_pure.
Axiom proof_of_p163_generate_integers_partial_solve_wit_2 : p163_generate_integers_partial_solve_wit_2.
Axiom proof_of_p163_generate_integers_partial_solve_wit_3_pure : p163_generate_integers_partial_solve_wit_3_pure.
Axiom proof_of_p163_generate_integers_partial_solve_wit_3 : p163_generate_integers_partial_solve_wit_3.

End VC_Correct.
