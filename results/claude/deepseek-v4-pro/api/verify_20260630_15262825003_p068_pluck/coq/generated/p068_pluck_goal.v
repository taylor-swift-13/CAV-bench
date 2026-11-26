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
Require Import p068_pluck.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p068_pluck -----*)

Definition p068_pluck_safety_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p068_pluck_safety_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (((Znth i input_l 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p068_pluck_safety_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p068_pluck_safety_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p068_pluck_safety_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (0) ((Znth i input_l 0)) (full_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p068_pluck_safety_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (0) ((Znth i input_l 0)) (full_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p068_pluck_safety_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (1) (i) ((replace_Znth (0) ((Znth i input_l 0)) (full_l)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p068_pluck_safety_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (1) (i) ((replace_Znth (0) ((Znth i input_l 0)) (full_l)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p068_pluck_safety_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) >= (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p068_pluck_safety_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (((Znth i input_l 0) % ( 2 ) ) <> 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p068_pluck_safety_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (1) (i) ((replace_Znth (0) ((Znth i input_l 0)) (full_l)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p068_pluck_safety_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (1) (i) ((replace_Znth (0) ((Znth i input_l 0)) (full_l)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p068_pluck_entail_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (full_l: (@list Z))  (out_size_val: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full retval_2 2 full_l )
.

Definition p068_pluck_entail_wit_2_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l_2: (@list Z)) (out_size_val_2: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val_2 = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (1) (i) ((replace_Znth (0) ((Znth i input_l 0)) (full_l_2)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (full_l: (@list Z))  (out_size_val: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_entail_wit_2_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l_2: (@list Z)) (out_size_val_2: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l_2 0)) ” 
  &&  “ (out_size_val_2 <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (1) (i) ((replace_Znth (0) ((Znth i input_l 0)) (full_l_2)))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (full_l: (@list Z))  (out_size_val: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_entail_wit_2_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l_2: (@list Z)) (out_size_val_2: Z) (data: Z) (out: Z) (i: Z) ,
  “ (((Znth i input_l 0) % ( 2 ) ) <> 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val_2)
  **  (IntArray.full data 2 full_l_2 )
|--
  EX (full_l: (@list Z))  (out_size_val: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_entail_wit_2_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l_2: (@list Z)) (out_size_val_2: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) >= (Znth 0 full_l_2 0)) ” 
  &&  “ (out_size_val_2 <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 full_l_2 )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val_2)
|--
  EX (full_l: (@list Z))  (out_size_val: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_return_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data_2: Z) (out: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data_2 2 full_l )
|--
  (EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 2) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_68_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 2 ))
  ||
  (EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 2) ” 
  &&  “ (output_size = 2) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_68_spec input_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 2 ))
.

Definition p068_pluck_partial_solve_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p068_pluck_partial_solve_wit_2_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p068_pluck_partial_solve_wit_2_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_68_pre input_l ) ” 
  &&  “ (list_nonnegative input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p068_pluck_partial_solve_wit_2 := p068_pluck_partial_solve_wit_2_pure -> p068_pluck_partial_solve_wit_2_aux.

Definition p068_pluck_partial_solve_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_partial_solve_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_partial_solve_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((data + (0 * sizeof(INT) ) )) # Int  |-> (Znth 0 full_l 0))
  **  (IntArray.missing_i data 0 0 2 full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
.

Definition p068_pluck_partial_solve_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
.

Definition p068_pluck_partial_solve_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
  **  (IntArray.full data 2 full_l )
|--
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((data + (0 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data 0 0 2 full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
.

Definition p068_pluck_partial_solve_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
.

Definition p068_pluck_partial_solve_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full data 2 full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((data + (0 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data 0 0 2 full_l )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
.

Definition p068_pluck_partial_solve_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (0) ((Znth i input_l 0)) (full_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ ((Znth i input_l 0) < (Znth 0 full_l 0)) ” 
  &&  “ (out_size_val <> 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((data + (1 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data 1 0 2 (replace_Znth (0) ((Znth i input_l 0)) (full_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
.

Definition p068_pluck_partial_solve_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (full_l: (@list Z)) (out_size_val: Z) (data: Z) (out: Z) (i: Z) ,
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (IntArray.full data 2 (replace_Znth (0) ((Znth i input_l 0)) (full_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
|--
  “ (out_size_val = 0) ” 
  &&  “ (((Znth i input_l 0) % ( 2 ) ) = 0) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((data + (1 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data 1 0 2 (replace_Znth (0) ((Znth i input_l 0)) (full_l)) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_val)
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p068_pluck_safety_wit_1 : p068_pluck_safety_wit_1.
Axiom proof_of_p068_pluck_safety_wit_2 : p068_pluck_safety_wit_2.
Axiom proof_of_p068_pluck_safety_wit_3 : p068_pluck_safety_wit_3.
Axiom proof_of_p068_pluck_safety_wit_4 : p068_pluck_safety_wit_4.
Axiom proof_of_p068_pluck_safety_wit_5 : p068_pluck_safety_wit_5.
Axiom proof_of_p068_pluck_safety_wit_6 : p068_pluck_safety_wit_6.
Axiom proof_of_p068_pluck_safety_wit_7 : p068_pluck_safety_wit_7.
Axiom proof_of_p068_pluck_safety_wit_8 : p068_pluck_safety_wit_8.
Axiom proof_of_p068_pluck_safety_wit_9 : p068_pluck_safety_wit_9.
Axiom proof_of_p068_pluck_safety_wit_10 : p068_pluck_safety_wit_10.
Axiom proof_of_p068_pluck_safety_wit_11 : p068_pluck_safety_wit_11.
Axiom proof_of_p068_pluck_safety_wit_12 : p068_pluck_safety_wit_12.
Axiom proof_of_p068_pluck_safety_wit_13 : p068_pluck_safety_wit_13.
Axiom proof_of_p068_pluck_safety_wit_14 : p068_pluck_safety_wit_14.
Axiom proof_of_p068_pluck_safety_wit_15 : p068_pluck_safety_wit_15.
Axiom proof_of_p068_pluck_safety_wit_16 : p068_pluck_safety_wit_16.
Axiom proof_of_p068_pluck_safety_wit_17 : p068_pluck_safety_wit_17.
Axiom proof_of_p068_pluck_safety_wit_18 : p068_pluck_safety_wit_18.
Axiom proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Axiom proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Axiom proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Axiom proof_of_p068_pluck_entail_wit_2_3 : p068_pluck_entail_wit_2_3.
Axiom proof_of_p068_pluck_entail_wit_2_4 : p068_pluck_entail_wit_2_4.
Axiom proof_of_p068_pluck_return_wit_1 : p068_pluck_return_wit_1.
Axiom proof_of_p068_pluck_partial_solve_wit_1 : p068_pluck_partial_solve_wit_1.
Axiom proof_of_p068_pluck_partial_solve_wit_2_pure : p068_pluck_partial_solve_wit_2_pure.
Axiom proof_of_p068_pluck_partial_solve_wit_2 : p068_pluck_partial_solve_wit_2.
Axiom proof_of_p068_pluck_partial_solve_wit_3 : p068_pluck_partial_solve_wit_3.
Axiom proof_of_p068_pluck_partial_solve_wit_4 : p068_pluck_partial_solve_wit_4.
Axiom proof_of_p068_pluck_partial_solve_wit_5 : p068_pluck_partial_solve_wit_5.
Axiom proof_of_p068_pluck_partial_solve_wit_6 : p068_pluck_partial_solve_wit_6.
Axiom proof_of_p068_pluck_partial_solve_wit_7 : p068_pluck_partial_solve_wit_7.
Axiom proof_of_p068_pluck_partial_solve_wit_8 : p068_pluck_partial_solve_wit_8.
Axiom proof_of_p068_pluck_partial_solve_wit_9 : p068_pluck_partial_solve_wit_9.
Axiom proof_of_p068_pluck_partial_solve_wit_10 : p068_pluck_partial_solve_wit_10.
Axiom proof_of_p068_pluck_partial_solve_wit_11 : p068_pluck_partial_solve_wit_11.

End VC_Correct.
