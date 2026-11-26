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
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_33_pre input_l ) ”
  &&  ((( &( "j" ) )) # Int  |-> 0)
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

Definition p033_sort_third_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * 3 )) ”
.

Definition p033_sort_third_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * 3 )) ”
.

Definition p033_sort_third_safety_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_11 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix_next: (@list Z)) (out: Z) (data: Z) (third: Z) (j: Z) (third_size: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (third_prefix_next = (third_values_prefix ((i + 1 )) (input_l))) ” 
  &&  “ ((Zlength (third_prefix_next)) = (i + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) third_prefix_next )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p033_sort_third_safety_wit_12 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (out: Z) (data: Z) (third: Z) (j: Z) (third_size: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (third_size) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = third_size) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size third_prefix )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p033_sort_third_safety_wit_13 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third: (@list Z)) (sorted_full_third: (@list Z)) (out: Z) (data: Z) (third: Z) (i: Z) (third_size: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = third_size) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_14 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third: (@list Z)) (sorted_full_third: (@list Z)) (out: Z) (data: Z) (third: Z) (i: Z) (third_size: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = third_size) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_15 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i <> (INT_MIN)) \/ (3 <> (-1))) ” 
  &&  “ (3 <> 0) ”
.

Definition p033_sort_third_safety_wit_16 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p033_sort_third_safety_wit_17 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p033_sort_third_safety_wit_18 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_prefix) ((cons ((Znth j sorted_full_third 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p033_sort_third_safety_wit_19 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_prefix) ((cons ((Znth j sorted_full_third 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p033_sort_third_safety_wit_20 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third: (@list Z)) (sorted_full_third: (@list Z)) (output_prefix_next: (@list Z)) (out: Z) (data: Z) (third: Z) (third_size: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix_next = (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix_next)) = (i + 1 )) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= (i + 1 )) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) output_prefix_next )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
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
  EX (third_prefix: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) = (third_count (l_size_pre))) ” 
  &&  “ (0 <= ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (((l_size_pre + 2 ) ÷ 3 ) <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_prefix = (third_values_prefix (0) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  (IntArray.seg retval_3 0 0 third_prefix )
  **  (IntArray.undef_seg retval_3 0 l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  (IntArray.seg third 0 (i + 1 ) (app (third_prefix) ((cons ((Znth (i * 3 ) input_l 0)) (nil)))) )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
|--
  EX (third_prefix_next: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (third_prefix_next = (third_values_prefix ((i + 1 )) (input_l))) ” 
  &&  “ ((Zlength (third_prefix_next)) = (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) third_prefix_next )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix_next: (@list Z)) (out: Z) (data: Z) (third: Z) (j: Z) (third_size: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (third_prefix_next = (third_values_prefix ((i + 1 )) (input_l))) ” 
  &&  “ ((Zlength (third_prefix_next)) = (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) third_prefix_next )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (third_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix ((i + 1 )) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 (i + 1 ) third_prefix )
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix_2: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i * 3 ) >= l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix_2 = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix_2)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix_2 )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (third_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (third_size) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = third_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size third_prefix )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (out: Z) (data: Z) (third: Z) (j: Z) (third_size: Z) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) ,
  “ (third_size = (Zlength (sorted_l))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation third_prefix sorted_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (third_size) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = third_size) ”
  &&  (IntArray.full third l_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (sorted_full_third: (@list Z))  (sorted_third: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = third_size) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third_2: (@list Z)) (sorted_full_third_2: (@list Z)) (out: Z) (data: Z) (third: Z) (i: Z) (third_size: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = third_size) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third_2)) = sorted_third_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_third_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_prefix: (@list Z))  (sorted_full_third: (@list Z))  (sorted_third: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (0) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = 0) ” 
  &&  “ (0 = (third_count (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (0 <= 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 0 output_prefix )
  **  (IntArray.undef_seg data 0 l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_7_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third_2: (@list Z)) (sorted_third_2: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third_2)) = sorted_third_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_third_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third_2 ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third_2))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_prefix) ((cons ((Znth j sorted_full_third_2 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_prefix_next: (@list Z))  (sorted_full_third: (@list Z))  (sorted_third: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix_next = (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix_next)) = (i + 1 )) ” 
  &&  “ ((j + 1 ) = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= third_size) ” 
  &&  “ ((j + 1 ) <= (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) output_prefix_next )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_7_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third_2: (@list Z)) (sorted_third_2: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third_2)) = sorted_third_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_third_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third_2 ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third_2))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_prefix) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full third l_size_pre sorted_full_third_2 )
|--
  EX (output_prefix_next: (@list Z))  (sorted_full_third: (@list Z))  (sorted_third: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix_next = (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix_next)) = (i + 1 )) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) output_prefix_next )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third_2: (@list Z)) (sorted_full_third_2: (@list Z)) (output_prefix_next: (@list Z)) (out: Z) (data: Z) (third: Z) (third_size: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third_2)) = sorted_third_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_third_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third_2 ) ” 
  &&  “ (output_prefix_next = (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_third_2))) ” 
  &&  “ ((Zlength (output_prefix_next)) = (i + 1 )) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) output_prefix_next )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_prefix: (@list Z))  (sorted_full_third: (@list Z))  (sorted_third: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix ((i + 1 )) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = (i + 1 )) ” 
  &&  “ (j = (third_count ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 (i + 1 ) output_prefix )
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_entail_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third_2: (@list Z)) (sorted_third_2: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ (i >= l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third_2))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third_2))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third_2)) = sorted_third_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_third_2 ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third_2 ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third_2))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_l: (@list Z))  (sorted_full_third: (@list Z))  (sorted_third: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_l)) = l_size_pre) ” 
  &&  “ (j = third_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_return_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third: (@list Z)) (sorted_full_third: (@list Z)) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (third: Z) (i: Z) (third_size: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_l_2 = (sort_third_output (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_l_2)) = l_size_pre) ” 
  &&  “ (j = third_size) ”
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
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  (((l_pre + ((i * 3 ) * sizeof(INT) ) )) # Int  |-> (Znth (i * 3 ) input_l 0))
  **  (IntArray.missing_i l_pre (i * 3 ) 0 l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
.

Definition p033_sort_third_partial_solve_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (i: Z) (third_size: Z) (j: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
  **  (IntArray.undef_seg third i l_size_pre )
|--
  “ ((i * 3 ) < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (i) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = i) ”
  &&  (((third + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg third (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 i third_prefix )
.

Definition p033_sort_third_partial_solve_wit_6_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (out: Z) (data: Z) (third: Z) (j: Z) (third_size: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (third_size) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = third_size) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size third_prefix )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (third_size = (Zlength (third_prefix))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p033_sort_third_partial_solve_wit_6_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (third_prefix: (@list Z)) (out: Z) (data: Z) (third: Z) (j: Z) (third_size: Z) (i: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (third_size) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = third_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.seg third 0 third_size third_prefix )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (third_size = (Zlength (third_prefix))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (i = third_size) ” 
  &&  “ (third_prefix = (third_values_prefix (third_size) (input_l))) ” 
  &&  “ ((Zlength (third_prefix)) = third_size) ”
  &&  (IntArray.seg third 0 third_size third_prefix )
  **  (IntArray.undef_seg third third_size l_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.undef_full data l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_6 := p033_sort_third_partial_solve_wit_6_pure -> p033_sort_third_partial_solve_wit_6_aux.

Definition p033_sort_third_partial_solve_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (((third + (j * sizeof(INT) ) )) # Int  |-> (Znth j sorted_full_third 0))
  **  (IntArray.missing_i third j 0 l_size_pre sorted_full_third )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (IntArray.full third l_size_pre sorted_full_third )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) = 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
.

Definition p033_sort_third_partial_solve_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (j: Z) (i: Z) (output_prefix: (@list Z)) (sorted_full_third: (@list Z)) (sorted_third: (@list Z)) (third_size: Z) (third: Z) (data: Z) (out: Z) ,
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i l_size_pre )
  **  (IntArray.full third l_size_pre sorted_full_third )
|--
  “ ((i % ( 3 ) ) <> 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_prefix = (sort_third_output_prefix (i) (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (j = (third_count (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= third_size) ” 
  &&  “ (j <= i) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.full third l_size_pre sorted_full_third )
.

Definition p033_sort_third_partial_solve_wit_11_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third: (@list Z)) (sorted_full_third: (@list Z)) (output_l: (@list Z)) (out: Z) (data: Z) (third: Z) (i: Z) (third_size: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_l)) = l_size_pre) ” 
  &&  “ (j = third_size) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "third" ) )) # Ptr  |-> third)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "third_size" ) )) # Int  |-> third_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ”
.

Definition p033_sort_third_partial_solve_wit_11_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (sorted_third: (@list Z)) (sorted_full_third: (@list Z)) (output_l: (@list Z)) (out: Z) (data: Z) (third: Z) (i: Z) (third_size: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_l)) = l_size_pre) ” 
  &&  “ (j = third_size) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full third l_size_pre sorted_full_third )
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (third <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (third <> 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < (INT_MAX - 2 )) ” 
  &&  “ (third_size = ((l_size_pre + 2 ) ÷ 3 )) ” 
  &&  “ (third_size = (third_count (l_size_pre))) ” 
  &&  “ (0 <= third_size) ” 
  &&  “ (third_size <= l_size_pre) ” 
  &&  “ (third_size = (Zlength (sorted_third))) ” 
  &&  “ (l_size_pre = (Zlength (sorted_full_third))) ” 
  &&  “ ((sublist (0) (third_size) (sorted_full_third)) = sorted_third) ” 
  &&  “ (sorted_int_list_by 1 sorted_third ) ” 
  &&  “ (Permutation (third_values_prefix (third_size) (input_l)) sorted_third ) ” 
  &&  “ (output_l = (sort_third_output (input_l) (sorted_third))) ” 
  &&  “ ((Zlength (output_l)) = l_size_pre) ” 
  &&  “ (j = third_size) ”
  &&  (IntArray.full third l_size_pre sorted_full_third )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> l_size_pre)
  **  (IntArray.full data l_size_pre output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p033_sort_third_partial_solve_wit_11 := p033_sort_third_partial_solve_wit_11_pure -> p033_sort_third_partial_solve_wit_11_aux.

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
Axiom proof_of_p033_sort_third_entail_wit_1 : p033_sort_third_entail_wit_1.
Axiom proof_of_p033_sort_third_entail_wit_2 : p033_sort_third_entail_wit_2.
Axiom proof_of_p033_sort_third_entail_wit_3 : p033_sort_third_entail_wit_3.
Axiom proof_of_p033_sort_third_entail_wit_4 : p033_sort_third_entail_wit_4.
Axiom proof_of_p033_sort_third_entail_wit_5 : p033_sort_third_entail_wit_5.
Axiom proof_of_p033_sort_third_entail_wit_6 : p033_sort_third_entail_wit_6.
Axiom proof_of_p033_sort_third_entail_wit_7_1 : p033_sort_third_entail_wit_7_1.
Axiom proof_of_p033_sort_third_entail_wit_7_2 : p033_sort_third_entail_wit_7_2.
Axiom proof_of_p033_sort_third_entail_wit_8 : p033_sort_third_entail_wit_8.
Axiom proof_of_p033_sort_third_entail_wit_9 : p033_sort_third_entail_wit_9.
Axiom proof_of_p033_sort_third_return_wit_1 : p033_sort_third_return_wit_1.
Axiom proof_of_p033_sort_third_partial_solve_wit_1 : p033_sort_third_partial_solve_wit_1.
Axiom proof_of_p033_sort_third_partial_solve_wit_2_pure : p033_sort_third_partial_solve_wit_2_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_2 : p033_sort_third_partial_solve_wit_2.
Axiom proof_of_p033_sort_third_partial_solve_wit_3_pure : p033_sort_third_partial_solve_wit_3_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_3 : p033_sort_third_partial_solve_wit_3.
Axiom proof_of_p033_sort_third_partial_solve_wit_4 : p033_sort_third_partial_solve_wit_4.
Axiom proof_of_p033_sort_third_partial_solve_wit_5 : p033_sort_third_partial_solve_wit_5.
Axiom proof_of_p033_sort_third_partial_solve_wit_6_pure : p033_sort_third_partial_solve_wit_6_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_6 : p033_sort_third_partial_solve_wit_6.
Axiom proof_of_p033_sort_third_partial_solve_wit_7 : p033_sort_third_partial_solve_wit_7.
Axiom proof_of_p033_sort_third_partial_solve_wit_8 : p033_sort_third_partial_solve_wit_8.
Axiom proof_of_p033_sort_third_partial_solve_wit_9 : p033_sort_third_partial_solve_wit_9.
Axiom proof_of_p033_sort_third_partial_solve_wit_10 : p033_sort_third_partial_solve_wit_10.
Axiom proof_of_p033_sort_third_partial_solve_wit_11_pure : p033_sort_third_partial_solve_wit_11_pure.
Axiom proof_of_p033_sort_third_partial_solve_wit_11 : p033_sort_third_partial_solve_wit_11.

End VC_Correct.
