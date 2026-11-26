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
Require Import p033_sort_third.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p033_sort_third -----*)

Definition p033_sort_third_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "third_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (((l_size_pre + 2 ) <> (INT_MIN)) \/ (3 <> (-1))) ” 
  &&  “ (3 <> 0) ”
.

Definition p033_sort_third_safety_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "third_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((l_size_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (l_size_pre + 2 )) ”
.

Definition p033_sort_third_safety_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "third_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p033_sort_third_safety_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "third_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 l_size_pre )
  **  ((( &( "third" ) )) # Ptr  |-> retval_3)
  **  ((( &( "third_size" ) )) # Int  |-> ((l_size_pre + 2 ) ÷ 3 ))
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * 3 )) ”
.

Definition p033_sort_third_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * 3 )) ”
.

Definition p033_sort_third_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) >= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ False ”
.

Definition p033_sort_third_safety_wit_11 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg third 0 (i + 1 ) (app ((third_values_prefix (i) (input_l))) ((cons ((Znth (i * 3 ) input_l 0)) (nil)))) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p033_sort_third_safety_wit_12 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg third 0 (i + 1 ) (app ((third_values_prefix (i) (input_l))) ((cons ((Znth (i * 3 ) input_l 0)) (nil)))) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p033_sort_third_safety_wit_13 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * 3 )) ”
.

Definition p033_sort_third_safety_wit_14 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_15 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * 3 )) ”
.

Definition p033_sort_third_safety_wit_16 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_17 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size (third_values_prefix (third_size) (input_l)) )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p033_sort_third_safety_wit_18 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) ,
  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full third l_size_pre sorted_full_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_19 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) ,
  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full third l_size_pre sorted_full_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_20 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ False ”
.

Definition p033_sort_third_safety_wit_21 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i <> (INT_MIN)) \/ (3 <> (-1))) ” 
  &&  “ (3 <> 0) ”
.

Definition p033_sort_third_safety_wit_22 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i <> (INT_MIN)) \/ (3 <> (-1))) ” 
  &&  “ (3 <> 0) ”
.

Definition p033_sort_third_safety_wit_23 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_24 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_25 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_26 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_27 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ False ”
.

Definition p033_sort_third_safety_wit_28 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l))) ((cons ((Znth j sorted_full_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p033_sort_third_safety_wit_29 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l))) ((cons ((Znth j sorted_full_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p033_sort_third_safety_wit_30 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full third l_size_pre sorted_full_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p033_sort_third_safety_wit_31 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full third l_size_pre sorted_full_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p033_sort_third_safety_wit_32 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l))) ((cons ((Znth j sorted_full_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p033_sort_third_entail_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  (IntArray.undef_full retval_3 l_size_pre )
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  (“ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) = (third_count (l_size_pre))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (0 <= ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) <= l_size_pre) ” 
  &&  “ ((0 * 3 ) < l_size_pre) ” 
  &&  “ (0 = (Zlength ((third_values_prefix (0) (input_l))))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  (IntArray.seg retval_3 0 0 (third_values_prefix (0) (input_l)) )
  **  (IntArray.undef_seg retval_3 0 l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (“ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) = (third_count (l_size_pre))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (0 <= ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) <= l_size_pre) ” 
  &&  “ (0 = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (0 = (Zlength ((third_values_prefix (0) (input_l))))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  (IntArray.seg retval_3 0 0 (third_values_prefix (0) (input_l)) )
  **  (IntArray.undef_seg retval_3 0 l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_2_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg third 0 (i + 1 ) (app ((third_values_prefix (i) (input_l))) ((cons ((Znth (i * 3 ) input_l 0)) (nil)))) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
|--
  (“ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (((i + 1 ) * 3 ) < l_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength ((third_values_prefix ((i + 1 )) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) (third_values_prefix ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (“ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i + 1 ) = third_size) ” 
  &&  “ ((i + 1 ) = (Zlength ((third_values_prefix ((i + 1 )) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) (third_values_prefix ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_2_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg third 0 (i + 1 ) (app ((third_values_prefix (i) (input_l))) ((cons ((Znth (i * 3 ) input_l 0)) (nil)))) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
|--
  (“ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (((i + 1 ) * 3 ) < l_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength ((third_values_prefix ((i + 1 )) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) (third_values_prefix ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (“ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i + 1 ) = third_size) ” 
  &&  “ ((i + 1 ) = (Zlength ((third_values_prefix ((i + 1 )) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) (third_values_prefix ((i + 1 )) (input_l)) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) >= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size (third_values_prefix (third_size) (input_l)) )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) ,
  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full third l_size_pre sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (third_count (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (0 < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 0 (sort_third_output_prefix (0) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data 0 l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (third_count (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ ((0 % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 0 (sort_third_output_prefix (0) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data 0 l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (third_count (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (0 = l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 0 (sort_third_output_prefix (0) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data 0 l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_5_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l_2))) ((cons ((Znth j sorted_full_l_2 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((j + 1 ) = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= third_size) ” 
  &&  “ ((j + 1 ) < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((j + 1 ) = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= third_size) ” 
  &&  “ (((i + 1 ) % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((j + 1 ) = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= third_size) ” 
  &&  “ ((i + 1 ) = l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_5_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l_2))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full third l_size_pre sorted_full_l_2 )
|--
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (((i + 1 ) % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i + 1 ) = l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_5_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app ((sort_third_output_prefix (i) (input_l) (sorted_l_2))) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full third l_size_pre sorted_full_l_2 )
|--
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (((i + 1 ) % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (EX (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i + 1 ) = l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p033_sort_third_entail_wit_6_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i >= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l_2)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_l: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_6_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i >= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l_2)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_l: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_6_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ (i >= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_l_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l_2)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l_2)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_l: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_return_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (sorted_full_l: (@list Z)) (output_l_2: (@list Z)) (third_size: Z) (out: Z) (data_2: Z) (third: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l_2 = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l_2 = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l_2))) ” 
  &&  “ (problem_33_spec input_l output_l_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data_2 l_size_pre output_l_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = l_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data output_size output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_2_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p033_sort_third_partial_solve_wit_2_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_2 := p033_sort_third_partial_solve_wit_2_pure -> p033_sort_third_partial_solve_wit_2_aux.

Definition p033_sort_third_partial_solve_wit_3_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "third" ) )) # Ptr  |->_)
  **  ((( &( "third_size" ) )) # Int  |-> ((l_size_pre + 2 ) ÷ 3 ))
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p033_sort_third_partial_solve_wit_3_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_3 := p033_sort_third_partial_solve_wit_3_pure -> p033_sort_third_partial_solve_wit_3_aux.

Definition p033_sort_third_partial_solve_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((l_pre + ((i * 3 ) * sizeof(INT) ) )) # Int  |-> (Znth (i * 3 ) input_l 0))
  **  (IntArray.missing_i l_pre (i * 3 ) 0 l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
.

Definition p033_sort_third_partial_solve_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
|--
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((third + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
.

Definition p033_sort_third_partial_solve_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((l_pre + ((i * 3 ) * sizeof(INT) ) )) # Int  |-> (Znth (i * 3 ) input_l 0))
  **  (IntArray.missing_i l_pre (i * 3 ) 0 l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
.

Definition p033_sort_third_partial_solve_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (i: Z) (third_size: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
  **  (IntArray.undef_seg third i l_size_pre )
|--
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (i = (Zlength ((third_values_prefix (i) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((third + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i (third_values_prefix (i) (input_l)) )
.

Definition p033_sort_third_partial_solve_wit_8_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size (third_values_prefix (third_size) (input_l)) )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p033_sort_third_partial_solve_wit_8_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size (third_values_prefix (third_size) (input_l)) )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength ((third_values_prefix (third_size) (input_l))))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.seg third 0 third_size (third_values_prefix (third_size) (input_l)) )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_8 := p033_sort_third_partial_solve_wit_8_pure -> p033_sort_third_partial_solve_wit_8_aux.

Definition p033_sort_third_partial_solve_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((third + (j * sizeof(INT) ) )) # Int  |-> (Znth j sorted_full_l 0))
  **  (IntArray.missing_i third j 0 l_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full third l_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_11 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
.

Definition p033_sort_third_partial_solve_wit_12 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
|--
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j < third_size) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.full third l_size_pre sorted_full_l )
.

Definition p033_sort_third_partial_solve_wit_13 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
.

Definition p033_sort_third_partial_solve_wit_14 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third: Z) (data: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (j: Z) (i: Z) (third_size: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_l )
|--
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i (sort_third_output_prefix (i) (input_l) (sorted_l)) )
  **  (IntArray.full third l_size_pre sorted_full_l )
.

Definition p033_sort_third_partial_solve_wit_15_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (sorted_full_l: (@list Z)) (output_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ”
.

Definition p033_sort_third_partial_solve_wit_15_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (sorted_full_l: (@list Z)) (output_l: (@list Z)) (third_size: Z) (out: Z) (data: Z) (third: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_l )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_l ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_l))) ” 
  &&  “ (output_l = (sort_third_output_prefix (l_size_pre) (input_l) (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_33_spec input_l output_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ”
  &&  (IntArray.full third l_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_15 := p033_sort_third_partial_solve_wit_15_pure -> p033_sort_third_partial_solve_wit_15_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p033_sort_third_safety_wit_1 : p033_sort_third_safety_wit_1.
Axiom proof_of_p033_sort_third_safety_wit_2 : p033_sort_third_safety_wit_2.
Axiom proof_of_p033_sort_third_safety_wit_3 : p033_sort_third_safety_wit_3.
Axiom proof_of_p033_sort_third_safety_wit_4 : p033_sort_third_safety_wit_4.
Axiom proof_of_p033_sort_third_safety_wit_5 : p033_sort_third_safety_wit_5.
Axiom proof_of_p033_sort_third_safety_wit_6 : p033_sort_third_safety_wit_6.
Axiom proof_of_p033_sort_third_safety_wit_7 : p033_sort_third_safety_wit_7.
Axiom proof_of_p033_sort_third_safety_wit_8 : p033_sort_third_safety_wit_8.
Axiom proof_of_p033_sort_third_safety_wit_9 : p033_sort_third_safety_wit_9.
Axiom proof_of_p033_sort_third_safety_wit_10 : p033_sort_third_safety_wit_10.
Axiom proof_of_p033_sort_third_safety_wit_11 : p033_sort_third_safety_wit_11.
Axiom proof_of_p033_sort_third_safety_wit_12 : p033_sort_third_safety_wit_12.
Axiom proof_of_p033_sort_third_safety_wit_13 : p033_sort_third_safety_wit_13.
Axiom proof_of_p033_sort_third_safety_wit_14 : p033_sort_third_safety_wit_14.
Axiom proof_of_p033_sort_third_safety_wit_15 : p033_sort_third_safety_wit_15.
Axiom proof_of_p033_sort_third_safety_wit_16 : p033_sort_third_safety_wit_16.
Axiom proof_of_p033_sort_third_safety_wit_17 : p033_sort_third_safety_wit_17.
Axiom proof_of_p033_sort_third_safety_wit_18 : p033_sort_third_safety_wit_18.
Axiom proof_of_p033_sort_third_safety_wit_19 : p033_sort_third_safety_wit_19.
Axiom proof_of_p033_sort_third_safety_wit_20 : p033_sort_third_safety_wit_20.
Axiom proof_of_p033_sort_third_safety_wit_21 : p033_sort_third_safety_wit_21.
Axiom proof_of_p033_sort_third_safety_wit_22 : p033_sort_third_safety_wit_22.
Axiom proof_of_p033_sort_third_safety_wit_23 : p033_sort_third_safety_wit_23.
Axiom proof_of_p033_sort_third_safety_wit_24 : p033_sort_third_safety_wit_24.
Axiom proof_of_p033_sort_third_safety_wit_25 : p033_sort_third_safety_wit_25.
Axiom proof_of_p033_sort_third_safety_wit_26 : p033_sort_third_safety_wit_26.
Axiom proof_of_p033_sort_third_safety_wit_27 : p033_sort_third_safety_wit_27.
Axiom proof_of_p033_sort_third_safety_wit_28 : p033_sort_third_safety_wit_28.
Axiom proof_of_p033_sort_third_safety_wit_29 : p033_sort_third_safety_wit_29.
Axiom proof_of_p033_sort_third_safety_wit_30 : p033_sort_third_safety_wit_30.
Axiom proof_of_p033_sort_third_safety_wit_31 : p033_sort_third_safety_wit_31.
Axiom proof_of_p033_sort_third_safety_wit_32 : p033_sort_third_safety_wit_32.
Axiom proof_of_p033_sort_third_entail_wit_1 : p033_sort_third_entail_wit_1.
Axiom proof_of_p033_sort_third_entail_wit_2_1 : p033_sort_third_entail_wit_2_1.
Axiom proof_of_p033_sort_third_entail_wit_2_2 : p033_sort_third_entail_wit_2_2.
Axiom proof_of_p033_sort_third_entail_wit_3 : p033_sort_third_entail_wit_3.
Axiom proof_of_p033_sort_third_entail_wit_4 : p033_sort_third_entail_wit_4.
Axiom proof_of_p033_sort_third_entail_wit_5_1 : p033_sort_third_entail_wit_5_1.
Axiom proof_of_p033_sort_third_entail_wit_5_2 : p033_sort_third_entail_wit_5_2.
Axiom proof_of_p033_sort_third_entail_wit_5_3 : p033_sort_third_entail_wit_5_3.
Axiom proof_of_p033_sort_third_entail_wit_6_1 : p033_sort_third_entail_wit_6_1.
Axiom proof_of_p033_sort_third_entail_wit_6_2 : p033_sort_third_entail_wit_6_2.
Axiom proof_of_p033_sort_third_entail_wit_6_3 : p033_sort_third_entail_wit_6_3.
Axiom proof_of_p033_sort_third_return_wit_1 : p033_sort_third_return_wit_1.
Axiom proof_of_p033_sort_third_partial_solve_wit_1 : p033_sort_third_partial_solve_wit_1.
Axiom proof_of_p033_sort_third_partial_solve_wit_2_pure : p033_sort_third_partial_solve_wit_2_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_2 : p033_sort_third_partial_solve_wit_2.
Axiom proof_of_p033_sort_third_partial_solve_wit_3_pure : p033_sort_third_partial_solve_wit_3_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_3 : p033_sort_third_partial_solve_wit_3.
Axiom proof_of_p033_sort_third_partial_solve_wit_4 : p033_sort_third_partial_solve_wit_4.
Axiom proof_of_p033_sort_third_partial_solve_wit_5 : p033_sort_third_partial_solve_wit_5.
Axiom proof_of_p033_sort_third_partial_solve_wit_6 : p033_sort_third_partial_solve_wit_6.
Axiom proof_of_p033_sort_third_partial_solve_wit_7 : p033_sort_third_partial_solve_wit_7.
Axiom proof_of_p033_sort_third_partial_solve_wit_8_pure : p033_sort_third_partial_solve_wit_8_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_8 : p033_sort_third_partial_solve_wit_8.
Axiom proof_of_p033_sort_third_partial_solve_wit_9 : p033_sort_third_partial_solve_wit_9.
Axiom proof_of_p033_sort_third_partial_solve_wit_10 : p033_sort_third_partial_solve_wit_10.
Axiom proof_of_p033_sort_third_partial_solve_wit_11 : p033_sort_third_partial_solve_wit_11.
Axiom proof_of_p033_sort_third_partial_solve_wit_12 : p033_sort_third_partial_solve_wit_12.
Axiom proof_of_p033_sort_third_partial_solve_wit_13 : p033_sort_third_partial_solve_wit_13.
Axiom proof_of_p033_sort_third_partial_solve_wit_14 : p033_sort_third_partial_solve_wit_14.
Axiom proof_of_p033_sort_third_partial_solve_wit_15_pure : p033_sort_third_partial_solve_wit_15_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_15 : p033_sort_third_partial_solve_wit_15.

End VC_Correct.
