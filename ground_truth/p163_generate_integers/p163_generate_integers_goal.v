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
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (PreH1 : (a_pre = a0)) (PreH2 : (b_pre = b0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) ,
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (a_pre = a0)) (PreH3 : (b_pre = b0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (a_pre = a0)) (PreH3 : (b_pre = b0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (b_pre < a_pre)) (PreH2 : (retval <> 0)) (PreH3 : (a_pre = a0)) (PreH4 : (b_pre = b0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) ,
  ((( &( "capacity" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p163_generate_integers_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (b_pre >= a_pre)) (PreH2 : (retval <> 0)) (PreH3 : (a_pre = a0)) (PreH4 : (b_pre = b0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) ,
  ((( &( "capacity" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p163_generate_integers_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (b_pre < a_pre)) (PreH3 : (retval <> 0)) (PreH4 : (a_pre = a0)) (PreH5 : (b_pre = b0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (b_pre >= a_pre)) (PreH3 : (retval <> 0)) (PreH4 : (a_pre = a0)) (PreH5 : (b_pre = b0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre < a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
|--
  “ False ”
.

Definition p163_generate_integers_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre >= a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 10 )
  **  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ False ”
.

Definition p163_generate_integers_safety_wit_10 := 
forall (b0: Z) (a0: Z) (m_addr_v: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i <= b)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) (PreH9 : (generate_bounds a0 b0 a b )) (PreH10 : (capacity = 10)) (PreH11 : (a <= i)) (PreH12 : (i <= (b + 1 ))) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= (i - a ))) (PreH15 : (generate_prefix a i b output_l )) (PreH16 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p163_generate_integers_safety_wit_11 := 
forall (b0: Z) (a0: Z) (m_addr_v: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i < 10)) (PreH2 : (i <= b)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) (PreH10 : (generate_bounds a0 b0 a b )) (PreH11 : (capacity = 10)) (PreH12 : (a <= i)) (PreH13 : (i <= (b + 1 ))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i - a ))) (PreH16 : (generate_prefix a i b output_l )) (PreH17 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ ((i <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p163_generate_integers_safety_wit_12 := 
forall (b0: Z) (a0: Z) (m_addr_v: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i < 10)) (PreH2 : (i <= b)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) (PreH10 : (generate_bounds a0 b0 a b )) (PreH11 : (capacity = 10)) (PreH12 : (a <= i)) (PreH13 : (i <= (b + 1 ))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i - a ))) (PreH16 : (generate_prefix a i b output_l )) (PreH17 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p163_generate_integers_safety_wit_13 := 
forall (b0: Z) (a0: Z) (m_addr_v: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i < 10)) (PreH2 : (i <= b)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) (PreH10 : (generate_bounds a0 b0 a b )) (PreH11 : (capacity = 10)) (PreH12 : (a <= i)) (PreH13 : (i <= (b + 1 ))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i - a ))) (PreH16 : (generate_prefix a i b output_l )) (PreH17 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p163_generate_integers_safety_wit_14 := 
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (m_addr_v: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (INT_MIN <= i)) (PreH15 : (i <= INT_MAX)) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= (i - a ))) (PreH18 : (output_size < 10)) (PreH19 : (generate_prefix a i b output_l )) (PreH20 : (output_size = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) 10 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p163_generate_integers_safety_wit_15 := 
(
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (m_addr_v: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= ((i + 1 ) - a ))) (PreH14 : (generate_prefix a (i + 1 ) b output_l )) (PreH15 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (m_addr_v: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= ((i + 1 ) - a ))) (PreH14 : (generate_prefix a (i + 1 ) b output_l )) (PreH15 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p163_generate_integers_safety_wit_15_split_goal_1 := 
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (m_addr_v: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= ((i + 1 ) - a ))) (PreH14 : (generate_prefix a (i + 1 ) b output_l )) (PreH15 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p163_generate_integers_safety_wit_15_split_goal_2 := 
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (m_addr_v: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= ((i + 1 ) - a ))) (PreH14 : (generate_prefix a (i + 1 ) b output_l )) (PreH15 : (output_size = (Zlength (output_l)))) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "m" ) )) # Int  |-> m_addr_v)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p163_generate_integers_entail_wit_1_1 := 
(
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre < a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (IntArray.undef_full retval_2 10 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 b_pre a_pre ) ” 
  &&  “ (10 = 10) ” 
  &&  “ (b_pre <= b_pre) ” 
  &&  “ (b_pre <= (a_pre + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (b_pre - b_pre )) ” 
  &&  “ (generate_prefix b_pre b_pre a_pre output_l ) ” 
  &&  “ (0 = (Zlength (output_l))) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 10 )
) \/
(
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre < a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  TT && emp 
|--
  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (generate_prefix b_pre b_pre a_pre (@nil Z) ) ” 
  &&  “ (generate_bounds a_pre b_pre b_pre a_pre ) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_1_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre < a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p163_generate_integers_entail_wit_1_1_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre < a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (generate_prefix b_pre b_pre a_pre (@nil Z) )
.

Definition p163_generate_integers_entail_wit_1_1_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre < a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (generate_bounds a_pre b_pre b_pre a_pre )
.

Definition p163_generate_integers_entail_wit_1_2 := 
(
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre >= a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (IntArray.undef_full retval_2 10 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a_pre b_pre ) ” 
  &&  “ (10 = 10) ” 
  &&  “ (a_pre <= a_pre) ” 
  &&  “ (a_pre <= (b_pre + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (a_pre - a_pre )) ” 
  &&  “ (generate_prefix a_pre a_pre b_pre output_l ) ” 
  &&  “ (0 = (Zlength (output_l))) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 10 )
) \/
(
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre >= a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  TT && emp 
|--
  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (generate_prefix a_pre a_pre b_pre (@nil Z) ) ” 
  &&  “ (generate_bounds a_pre b_pre a_pre b_pre ) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_1_2_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre >= a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p163_generate_integers_entail_wit_1_2_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre >= a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (generate_prefix a_pre a_pre b_pre (@nil Z) )
.

Definition p163_generate_integers_entail_wit_1_2_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (b_pre >= a_pre)) (PreH4 : (retval <> 0)) (PreH5 : (a_pre = a0)) (PreH6 : (b_pre = b0)) (PreH7 : (problem_163_pre a0 b0 )) (PreH8 : (0 < a0)) (PreH9 : (a0 < INT_MAX)) (PreH10 : (0 < b0)) (PreH11 : (b0 < INT_MAX)) ,
  (generate_bounds a_pre b_pre a_pre b_pre )
.

Definition p163_generate_integers_entail_wit_2 := 
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i - a )) ” 
  &&  “ (output_size < 10) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
) \/
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  TT && emp 
|--
  “ (output_size < 10) ” 
  &&  “ (INT_MIN <= i) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_2_split_goal_1 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  (output_size < 10)
.

Definition p163_generate_integers_entail_wit_2_split_goal_2 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) = 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  (INT_MIN <= i)
.

Definition p163_generate_integers_entail_wit_3 := 
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (INT_MIN <= i)) (PreH15 : (i <= INT_MAX)) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= (i - a ))) (PreH18 : (output_size < 10)) (PreH19 : (generate_prefix a i b output_l_2 )) (PreH20 : (output_size = (Zlength (output_l_2)))) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) 10 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= ((i + 1 ) - a )) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) 10 )
) \/
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (INT_MIN <= i)) (PreH15 : (i <= INT_MAX)) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= (i - a ))) (PreH18 : (output_size < 10)) (PreH19 : (generate_prefix a i b output_l_2 )) (PreH20 : (output_size = (Zlength (output_l_2)))) ,
  TT && emp 
|--
  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (i) ((@nil Z)))))))) ” 
  &&  “ (generate_prefix a (i + 1 ) b (app (output_l_2) ((cons (i) ((@nil Z))))) ) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_3_split_goal_1 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (INT_MIN <= i)) (PreH15 : (i <= INT_MAX)) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= (i - a ))) (PreH18 : (output_size < 10)) (PreH19 : (generate_prefix a i b output_l_2 )) (PreH20 : (output_size = (Zlength (output_l_2)))) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (i) ((@nil Z))))))))
.

Definition p163_generate_integers_entail_wit_3_split_goal_2 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (INT_MIN <= i)) (PreH15 : (i <= INT_MAX)) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= (i - a ))) (PreH18 : (output_size < 10)) (PreH19 : (generate_prefix a i b output_l_2 )) (PreH20 : (output_size = (Zlength (output_l_2)))) ,
  (generate_prefix a (i + 1 ) b (app (output_l_2) ((cons (i) ((@nil Z))))) )
.

Definition p163_generate_integers_entail_wit_4_1 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= ((i + 1 ) - a ))) (PreH16 : (generate_prefix a (i + 1 ) b output_l_2 )) (PreH17 : (output_size = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 10 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= ((i + 1 ) - a )) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
.

Definition p163_generate_integers_entail_wit_4_2 := 
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i >= 10)) (PreH2 : (i <= b)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) (PreH10 : (generate_bounds a0 b0 a b )) (PreH11 : (capacity = 10)) (PreH12 : (a <= i)) (PreH13 : (i <= (b + 1 ))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i - a ))) (PreH16 : (generate_prefix a i b output_l_2 )) (PreH17 : (output_size = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= ((i + 1 ) - a )) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
) \/
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i >= 10)) (PreH2 : (i <= b)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) (PreH10 : (generate_bounds a0 b0 a b )) (PreH11 : (capacity = 10)) (PreH12 : (a <= i)) (PreH13 : (i <= (b + 1 ))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i - a ))) (PreH16 : (generate_prefix a i b output_l_2 )) (PreH17 : (output_size = (Zlength (output_l_2)))) ,
  TT && emp 
|--
  “ (generate_prefix a (i + 1 ) b output_l_2 ) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_4_2_split_goal_1 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i >= 10)) (PreH2 : (i <= b)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) (PreH10 : (generate_bounds a0 b0 a b )) (PreH11 : (capacity = 10)) (PreH12 : (a <= i)) (PreH13 : (i <= (b + 1 ))) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= (i - a ))) (PreH16 : (generate_prefix a i b output_l_2 )) (PreH17 : (output_size = (Zlength (output_l_2)))) ,
  (generate_prefix a (i + 1 ) b output_l_2 )
.

Definition p163_generate_integers_entail_wit_4_3 := 
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= ((i + 1 ) - a )) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
) \/
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  TT && emp 
|--
  “ (generate_prefix a (i + 1 ) b output_l_2 ) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_4_3_split_goal_1 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : ((i % ( 2 ) ) <> 0)) (PreH2 : (i < 10)) (PreH3 : (i <= b)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (problem_163_pre a0 b0 )) (PreH7 : (0 < a0)) (PreH8 : (a0 < INT_MAX)) (PreH9 : (0 < b0)) (PreH10 : (b0 < INT_MAX)) (PreH11 : (generate_bounds a0 b0 a b )) (PreH12 : (capacity = 10)) (PreH13 : (a <= i)) (PreH14 : (i <= (b + 1 ))) (PreH15 : (0 <= output_size)) (PreH16 : (output_size <= (i - a ))) (PreH17 : (generate_prefix a i b output_l_2 )) (PreH18 : (output_size = (Zlength (output_l_2)))) ,
  (generate_prefix a (i + 1 ) b output_l_2 )
.

Definition p163_generate_integers_entail_wit_5 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= ((i + 1 ) - a ))) (PreH14 : (generate_prefix a (i + 1 ) b output_l_2 )) (PreH15 : (output_size = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 10 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (b + 1 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= ((i + 1 ) - a )) ” 
  &&  “ (generate_prefix a (i + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size capacity )
.

Definition p163_generate_integers_entail_wit_6 := 
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i > b)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) (PreH9 : (generate_bounds a0 b0 a b )) (PreH10 : (capacity = 10)) (PreH11 : (a <= i)) (PreH12 : (i <= (b + 1 ))) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= (i - a ))) (PreH15 : (generate_prefix a i b output_l_2 )) (PreH16 : (output_size = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size capacity )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (i = (b + 1 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 10) ” 
  &&  “ (generate_prefix a (b + 1 ) b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
) \/
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i > b)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) (PreH9 : (generate_bounds a0 b0 a b )) (PreH10 : (capacity = 10)) (PreH11 : (a <= i)) (PreH12 : (i <= (b + 1 ))) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= (i - a ))) (PreH15 : (generate_prefix a i b output_l_2 )) (PreH16 : (output_size = (Zlength (output_l_2)))) ,
  TT && emp 
|--
  “ (generate_prefix a (b + 1 ) b output_l_2 ) ” 
  &&  “ (output_size <= 10) ”
  &&  emp
).

Definition p163_generate_integers_entail_wit_6_split_goal_1 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i > b)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) (PreH9 : (generate_bounds a0 b0 a b )) (PreH10 : (capacity = 10)) (PreH11 : (a <= i)) (PreH12 : (i <= (b + 1 ))) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= (i - a ))) (PreH15 : (generate_prefix a i b output_l_2 )) (PreH16 : (output_size = (Zlength (output_l_2)))) ,
  (generate_prefix a (b + 1 ) b output_l_2 )
.

Definition p163_generate_integers_entail_wit_6_split_goal_2 := 
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (capacity: Z) (a: Z) (b: Z) (data: Z) (out: Z) (PreH1 : (i > b)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_163_pre a0 b0 )) (PreH5 : (0 < a0)) (PreH6 : (a0 < INT_MAX)) (PreH7 : (0 < b0)) (PreH8 : (b0 < INT_MAX)) (PreH9 : (generate_bounds a0 b0 a b )) (PreH10 : (capacity = 10)) (PreH11 : (a <= i)) (PreH12 : (i <= (b + 1 ))) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= (i - a ))) (PreH15 : (generate_prefix a i b output_l_2 )) (PreH16 : (output_size = (Zlength (output_l_2)))) ,
  (output_size <= 10)
.

Definition p163_generate_integers_return_wit_1 := 
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (b: Z) (a: Z) (capacity_2: Z) (i: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity_2 = 10)) (PreH10 : (i = (b + 1 ))) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= 10)) (PreH13 : (generate_prefix a (b + 1 ) b output_l_2 )) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 10 )
|--
  EX (output_l: (@list Z))  (capacity: Z)  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= capacity) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (problem_163_spec a0 b0 output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
) \/
(
forall (b0: Z) (a0: Z) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (b: Z) (a: Z) (capacity_2: Z) (i: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity_2 = 10)) (PreH10 : (i = (b + 1 ))) (PreH11 : (0 <= output_size_2)) (PreH12 : (output_size_2 <= 10)) (PreH13 : (generate_prefix a (b + 1 ) b output_l_2 )) (PreH14 : (output_size_2 = (Zlength (output_l_2)))) ,
  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 10 )
|--
  EX (output_l: (@list Z)) ,
  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= 10) ” 
  &&  “ (problem_163_spec a0 b0 output_l ) ”
  &&  (IntArray.seg data_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data_2 (Zlength (output_l)) 10 )
).

Definition p163_generate_integers_partial_solve_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (PreH1 : (a_pre = a0)) (PreH2 : (b_pre = b0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) ,
  TT && emp 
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
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (b_pre < a_pre)) (PreH2 : (retval <> 0)) (PreH3 : (a_pre = a0)) (PreH4 : (b_pre = b0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) ,
  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> a_pre)
  **  ((( &( "a" ) )) # Int  |-> b_pre)
  **  ((( &( "b" ) )) # Int  |-> a_pre)
|--
  “ (10 >= 0) ” 
  &&  “ (10 < INT_MAX) ”
.

Definition p163_generate_integers_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (b_pre < a_pre)) (PreH2 : (retval <> 0)) (PreH3 : (a_pre = a0)) (PreH4 : (b_pre = b0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p163_generate_integers_partial_solve_wit_2 := p163_generate_integers_partial_solve_wit_2_pure -> p163_generate_integers_partial_solve_wit_2_aux.

Definition p163_generate_integers_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (b_pre >= a_pre)) (PreH2 : (retval <> 0)) (PreH3 : (a_pre = a0)) (PreH4 : (b_pre = b0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) ,
  ((( &( "capacity" ) )) # Int  |-> 10)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "m" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "b" ) )) # Int  |-> b_pre)
|--
  “ (10 >= 0) ” 
  &&  “ (10 < INT_MAX) ”
.

Definition p163_generate_integers_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (b0: Z) (a0: Z) (retval: Z) (PreH1 : (b_pre >= a_pre)) (PreH2 : (retval <> 0)) (PreH3 : (a_pre = a0)) (PreH4 : (b_pre = b0)) (PreH5 : (problem_163_pre a0 b0 )) (PreH6 : (0 < a0)) (PreH7 : (a0 < INT_MAX)) (PreH8 : (0 < b0)) (PreH9 : (b0 < INT_MAX)) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p163_generate_integers_partial_solve_wit_3 := p163_generate_integers_partial_solve_wit_3_pure -> p163_generate_integers_partial_solve_wit_3_aux.

Definition p163_generate_integers_partial_solve_wit_4 := 
forall (b0: Z) (a0: Z) (output_l: (@list Z)) (out: Z) (data: Z) (b: Z) (a: Z) (capacity: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_163_pre a0 b0 )) (PreH4 : (0 < a0)) (PreH5 : (a0 < INT_MAX)) (PreH6 : (0 < b0)) (PreH7 : (b0 < INT_MAX)) (PreH8 : (generate_bounds a0 b0 a b )) (PreH9 : (capacity = 10)) (PreH10 : (a <= i)) (PreH11 : (i <= b)) (PreH12 : (i < 10)) (PreH13 : ((i % ( 2 ) ) = 0)) (PreH14 : (INT_MIN <= i)) (PreH15 : (i <= INT_MAX)) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= (i - a ))) (PreH18 : (output_size < 10)) (PreH19 : (generate_prefix a i b output_l )) (PreH20 : (output_size = (Zlength (output_l)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 10 )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_163_pre a0 b0 ) ” 
  &&  “ (0 < a0) ” 
  &&  “ (a0 < INT_MAX) ” 
  &&  “ (0 < b0) ” 
  &&  “ (b0 < INT_MAX) ” 
  &&  “ (generate_bounds a0 b0 a b ) ” 
  &&  “ (capacity = 10) ” 
  &&  “ (a <= i) ” 
  &&  “ (i <= b) ” 
  &&  “ (i < 10) ” 
  &&  “ ((i % ( 2 ) ) = 0) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i - a )) ” 
  &&  “ (output_size < 10) ” 
  &&  “ (generate_prefix a i b output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) 10 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
.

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
Axiom proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Axiom proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Axiom proof_of_p163_generate_integers_entail_wit_2 : p163_generate_integers_entail_wit_2.
Axiom proof_of_p163_generate_integers_entail_wit_3 : p163_generate_integers_entail_wit_3.
Axiom proof_of_p163_generate_integers_entail_wit_4_1 : p163_generate_integers_entail_wit_4_1.
Axiom proof_of_p163_generate_integers_entail_wit_4_2 : p163_generate_integers_entail_wit_4_2.
Axiom proof_of_p163_generate_integers_entail_wit_4_3 : p163_generate_integers_entail_wit_4_3.
Axiom proof_of_p163_generate_integers_entail_wit_5 : p163_generate_integers_entail_wit_5.
Axiom proof_of_p163_generate_integers_entail_wit_6 : p163_generate_integers_entail_wit_6.
Axiom proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Axiom proof_of_p163_generate_integers_partial_solve_wit_1 : p163_generate_integers_partial_solve_wit_1.
Axiom proof_of_p163_generate_integers_partial_solve_wit_2_pure : p163_generate_integers_partial_solve_wit_2_pure.
Axiom proof_of_p163_generate_integers_partial_solve_wit_2 : p163_generate_integers_partial_solve_wit_2.
Axiom proof_of_p163_generate_integers_partial_solve_wit_3_pure : p163_generate_integers_partial_solve_wit_3_pure.
Axiom proof_of_p163_generate_integers_partial_solve_wit_3 : p163_generate_integers_partial_solve_wit_3.
Axiom proof_of_p163_generate_integers_partial_solve_wit_4 : p163_generate_integers_partial_solve_wit_4.

End VC_Correct.
