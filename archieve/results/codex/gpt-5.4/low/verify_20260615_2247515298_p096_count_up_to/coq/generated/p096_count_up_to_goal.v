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
Require Import p096_count_up_to.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p096_count_up_to -----*)

Definition p096_count_up_to_safety_wit_1 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_2 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_3 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p096_count_up_to_safety_wit_4 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (n_pre > 2) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p096_count_up_to_safety_wit_5 := 
forall (n_pre: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_6 := 
forall (n_pre: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (i = 2) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size nil )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_7 := 
forall (n_pre: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (i = 2) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size nil )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_8 := 
forall (n_pre: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_9 := 
forall (n_pre: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_10 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_11 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (d <= 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ False ”
.

Definition p096_count_up_to_safety_wit_12 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ (d <> (-1))) ” 
  &&  “ (d <> 0) ”
.

Definition p096_count_up_to_safety_wit_13 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ (d <> (-1))) ” 
  &&  “ (d <> 0) ”
.

Definition p096_count_up_to_safety_wit_14 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_15 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) = 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_16 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) <> 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_17 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) <> 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_18 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) = 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_19 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) = 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (d = (Znth j output_l 0)) ” 
  &&  “ (0 < d) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_20 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_21 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_22 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_23 := 
forall (n_pre: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (i = 2) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size nil )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_entail_wit_1 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (n_pre > 2) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 = out_data) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (count_up_to_state 2 output_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 n_pre )
.

Definition p096_count_up_to_entail_wit_2 := 
forall (n_pre: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (i = 2) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size nil )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_3 := 
forall (n_pre: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (prime_test_state i output_l 0 1 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_4 := 
forall (n_pre: Z) (isp: Z) (j: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (output_l = (app (l1) ((cons ((Znth j output_l 0)) (l2))))) ” 
  &&  “ (j = (Zlength (l1))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 j l1 )
  **  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j output_l 0))
  **  (IntArray.seg data (j + 1 ) output_size l2 )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_5 := 
forall (n_pre: Z) (output_l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (output_l = (app (l1) ((cons ((Znth j output_l 0)) (l2))))) ” 
  &&  “ (j = (Zlength (l1))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 j l1 )
  **  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j output_l 0))
  **  (IntArray.seg data (j + 1 ) output_size l2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l_2: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ ((Znth j output_l 0) = (Znth j output_l_2 0)) ” 
  &&  “ (0 < (Znth j output_l 0)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_6_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) = 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (d = (Znth j output_l_2 0)) ” 
  &&  “ (0 < d) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (prime_test_state i output_l (j + 1 ) 0 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_6_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ ((i % ( d ) ) <> 0) ” 
  &&  “ (d <= (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (d = (Znth j output_l_2 0)) ” 
  &&  “ (0 < d) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l (j + 1 ) isp ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_7_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (d > (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (d = (Znth j output_l_2 0)) ” 
  &&  “ (0 < d) ” 
  &&  “ (isp <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_7_2 := 
forall (n_pre: Z) (isp: Z) (j: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_8_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  EX (isp: Z)  (j: Z)  (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_8_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) (d: Z) ,
  “ (d > (i ÷ d )) ” 
  &&  “ (d > 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (d = (Znth j output_l_2 0)) ” 
  &&  “ (0 < d) ” 
  &&  “ (isp = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_8_3 := 
forall (n_pre: Z) (isp: Z) (j: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (isp = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_9_1 := 
forall (n_pre: Z) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (i = 2) ” 
  &&  “ (INT_MIN <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size nil )
  **  (((data + (output_size * sizeof(INT) ) )) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= n_pre) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "d" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_9_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_10_1 := 
forall (n_pre: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_entail_wit_10_2 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (n_pre <= 2) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 = out_data) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 n_pre )
.

Definition p096_count_up_to_return_wit_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (out_data: Z) (output_size_2: Z) ,
  “ (out <> 0) ” 
  &&  “ (data_2 = out_data) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 n_pre )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_partial_solve_wit_1 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  emp
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  emp
.

Definition p096_count_up_to_partial_solve_wit_2_pure := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p096_count_up_to_partial_solve_wit_2_aux := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p096_count_up_to_partial_solve_wit_2 := p096_count_up_to_partial_solve_wit_2_pure -> p096_count_up_to_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p096_count_up_to_safety_wit_1 : p096_count_up_to_safety_wit_1.
Axiom proof_of_p096_count_up_to_safety_wit_2 : p096_count_up_to_safety_wit_2.
Axiom proof_of_p096_count_up_to_safety_wit_3 : p096_count_up_to_safety_wit_3.
Axiom proof_of_p096_count_up_to_safety_wit_4 : p096_count_up_to_safety_wit_4.
Axiom proof_of_p096_count_up_to_safety_wit_5 : p096_count_up_to_safety_wit_5.
Axiom proof_of_p096_count_up_to_safety_wit_6 : p096_count_up_to_safety_wit_6.
Axiom proof_of_p096_count_up_to_safety_wit_7 : p096_count_up_to_safety_wit_7.
Axiom proof_of_p096_count_up_to_safety_wit_8 : p096_count_up_to_safety_wit_8.
Axiom proof_of_p096_count_up_to_safety_wit_9 : p096_count_up_to_safety_wit_9.
Axiom proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Axiom proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Axiom proof_of_p096_count_up_to_safety_wit_12 : p096_count_up_to_safety_wit_12.
Axiom proof_of_p096_count_up_to_safety_wit_13 : p096_count_up_to_safety_wit_13.
Axiom proof_of_p096_count_up_to_safety_wit_14 : p096_count_up_to_safety_wit_14.
Axiom proof_of_p096_count_up_to_safety_wit_15 : p096_count_up_to_safety_wit_15.
Axiom proof_of_p096_count_up_to_safety_wit_16 : p096_count_up_to_safety_wit_16.
Axiom proof_of_p096_count_up_to_safety_wit_17 : p096_count_up_to_safety_wit_17.
Axiom proof_of_p096_count_up_to_safety_wit_18 : p096_count_up_to_safety_wit_18.
Axiom proof_of_p096_count_up_to_safety_wit_19 : p096_count_up_to_safety_wit_19.
Axiom proof_of_p096_count_up_to_safety_wit_20 : p096_count_up_to_safety_wit_20.
Axiom proof_of_p096_count_up_to_safety_wit_21 : p096_count_up_to_safety_wit_21.
Axiom proof_of_p096_count_up_to_safety_wit_22 : p096_count_up_to_safety_wit_22.
Axiom proof_of_p096_count_up_to_safety_wit_23 : p096_count_up_to_safety_wit_23.
Axiom proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Axiom proof_of_p096_count_up_to_entail_wit_2 : p096_count_up_to_entail_wit_2.
Axiom proof_of_p096_count_up_to_entail_wit_3 : p096_count_up_to_entail_wit_3.
Axiom proof_of_p096_count_up_to_entail_wit_4 : p096_count_up_to_entail_wit_4.
Axiom proof_of_p096_count_up_to_entail_wit_5 : p096_count_up_to_entail_wit_5.
Axiom proof_of_p096_count_up_to_entail_wit_6_1 : p096_count_up_to_entail_wit_6_1.
Axiom proof_of_p096_count_up_to_entail_wit_6_2 : p096_count_up_to_entail_wit_6_2.
Axiom proof_of_p096_count_up_to_entail_wit_7_1 : p096_count_up_to_entail_wit_7_1.
Axiom proof_of_p096_count_up_to_entail_wit_7_2 : p096_count_up_to_entail_wit_7_2.
Axiom proof_of_p096_count_up_to_entail_wit_8_1 : p096_count_up_to_entail_wit_8_1.
Axiom proof_of_p096_count_up_to_entail_wit_8_2 : p096_count_up_to_entail_wit_8_2.
Axiom proof_of_p096_count_up_to_entail_wit_8_3 : p096_count_up_to_entail_wit_8_3.
Axiom proof_of_p096_count_up_to_entail_wit_9_1 : p096_count_up_to_entail_wit_9_1.
Axiom proof_of_p096_count_up_to_entail_wit_9_2 : p096_count_up_to_entail_wit_9_2.
Axiom proof_of_p096_count_up_to_entail_wit_10_1 : p096_count_up_to_entail_wit_10_1.
Axiom proof_of_p096_count_up_to_entail_wit_10_2 : p096_count_up_to_entail_wit_10_2.
Axiom proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Axiom proof_of_p096_count_up_to_partial_solve_wit_1 : p096_count_up_to_partial_solve_wit_1.
Axiom proof_of_p096_count_up_to_partial_solve_wit_2_pure : p096_count_up_to_partial_solve_wit_2_pure.
Axiom proof_of_p096_count_up_to_partial_solve_wit_2 : p096_count_up_to_partial_solve_wit_2.

End VC_Correct.
