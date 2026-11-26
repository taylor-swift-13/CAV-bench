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
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data0: Z) (d0: Z) (out0: Z) ,
  “ (i < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_6 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data0 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_7 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data0 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_8 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data0: Z) (d0: Z) (out0: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_9 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data0: Z) (d0: Z) (out0: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_10 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_11 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (d0 <= 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ False ”
.

Definition p096_count_up_to_safety_wit_12 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ (d0 <> (-1))) ” 
  &&  “ (d0 <> 0) ”
.

Definition p096_count_up_to_safety_wit_13 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ (d0 <> (-1))) ” 
  &&  “ (d0 <> 0) ”
.

Definition p096_count_up_to_safety_wit_14 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_15 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) = 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_16 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) <> 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_17 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) <> 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_18 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) = 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_19 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) = 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_20 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg data0 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_21 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg data0 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_22 := 
forall (n_pre: Z) (out0: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (output_l2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l2))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l2 ) ” 
  &&  “ ((isp <> 0) -> (output_l2 = (app (output_l) ((cons (i) (nil)))))) ” 
  &&  “ ((isp = 0) -> (output_l2 = output_l)) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_23 := 
forall (n_pre: Z) (out0: Z) (d0: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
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
  &&  ((( &( "d" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z))  (d0: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state 2 output_l ) ”
  &&  ((( &( "d" ) )) # Int  |-> d0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 n_pre )
.

Definition p096_count_up_to_entail_wit_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data0: Z) (out0: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_3 := 
forall (n_pre: Z) (data0: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  (IntArray.seg data0 0 (output_size + 1 ) (app (output_l_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
|--
  EX (output_l: (@list Z))  (out0: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_4 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data0: Z) (out0: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 = 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l 0 1 ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_5 := 
forall (n_pre: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (j = 0) ” 
  &&  “ (isp = 1) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_6 := 
forall (n_pre: Z) (output_l: (@list Z)) (isp: Z) (j: Z) (output_size: Z) (i: Z) (data0: Z) ,
  “ (j < output_size) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l_2: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) = (Znth j output_l_2 0)) ” 
  &&  “ (2 <= (Znth (j - 0 ) output_l 0)) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) < i) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_7_1 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) = 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l_2 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l (j + 1 ) 0 ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_7_2 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ ((i % ( d0 ) ) <> 0) ” 
  &&  “ (d0 <= (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l_2 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l (j + 1 ) isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_8_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (isp: Z) (j: Z) (output_size: Z) (i: Z) (data0: Z) ,
  “ (j >= output_size) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_8_2 := 
forall (n_pre: Z) (d0: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (d0 > (i ÷ d0 )) ” 
  &&  “ (d0 > 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (d0 = (Znth j output_l_2 0)) ” 
  &&  “ (2 <= d0) ” 
  &&  “ (d0 < i) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_9_1 := 
forall (n_pre: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg data0 0 (output_size + 1 ) (app (output_l_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
|--
  EX (output_l: (@list Z))  (output_l2: (@list Z))  (out0: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (output_size + 1 )) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l2))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l2 ) ” 
  &&  “ ((isp <> 0) -> (output_l2 = (app (output_l) ((cons (i) (nil)))))) ” 
  &&  “ ((isp = 0) -> (output_l2 = output_l)) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 (output_size + 1 ) output_l2 )
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
.

Definition p096_count_up_to_entail_wit_9_2 := 
forall (n_pre: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (prime_test_state i output_l_2 j isp ) ” 
  &&  “ (isp = 0) ”
  &&  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z))  (output_l2: (@list Z))  (out0: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l2))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l2 ) ” 
  &&  “ ((isp <> 0) -> (output_l2 = (app (output_l) ((cons (i) (nil)))))) ” 
  &&  “ ((isp = 0) -> (output_l2 = output_l)) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_10_1 := 
forall (n_pre: Z) (out0: Z) (data0: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l_2 ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_10_2 := 
forall (n_pre: Z) (out0: Z) (data0: Z) (output_l_2: (@list Z)) (output_l2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l2 ) ” 
  &&  “ ((isp <> 0) -> (output_l2 = (app (output_l_2) ((cons (i) (nil)))))) ” 
  &&  “ ((isp = 0) -> (output_l2 = output_l_2)) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_11_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data0: Z) (out0: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l_2 )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_entail_wit_11_2 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (n_pre <= 2) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z))  (d0: Z)  (i0: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "d" ) )) # Int  |-> d0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 n_pre )
.

Definition p096_count_up_to_return_wit_1 := 
forall (n_pre: Z) (out0: Z) (data0: Z) (output_l_2: (@list Z)) (output_size_2: Z) ,
  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= n_pre) ” 
  &&  “ (output_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (problem_96_spec n_pre output_l_2 ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data0 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data0 output_size_2 n_pre )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out0 <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((out0)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out0)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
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

Definition p096_count_up_to_partial_solve_wit_3 := 
forall (n_pre: Z) (data0: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (output_size = 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (((data0 + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
  **  (IntArray.seg data0 0 output_size output_l )
.

Definition p096_count_up_to_partial_solve_wit_4 := 
forall (n_pre: Z) (output_l: (@list Z)) (isp: Z) (j: Z) (output_size: Z) (i: Z) (data0: Z) ,
  “ (j < output_size) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (j < output_size) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (((data0 + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) output_l 0))
  **  (IntArray.missing_i data0 j 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
.

Definition p096_count_up_to_partial_solve_wit_5 := 
forall (n_pre: Z) (data0: Z) (output_l: (@list Z)) (i: Z) (output_size: Z) (j: Z) (isp: Z) ,
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg data0 0 output_size output_l )
  **  (IntArray.undef_seg data0 output_size n_pre )
|--
  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 < i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (((data0 + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data0 (output_size + 1 ) n_pre )
  **  (IntArray.seg data0 0 output_size output_l )
.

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
Axiom proof_of_p096_count_up_to_entail_wit_6 : p096_count_up_to_entail_wit_6.
Axiom proof_of_p096_count_up_to_entail_wit_7_1 : p096_count_up_to_entail_wit_7_1.
Axiom proof_of_p096_count_up_to_entail_wit_7_2 : p096_count_up_to_entail_wit_7_2.
Axiom proof_of_p096_count_up_to_entail_wit_8_1 : p096_count_up_to_entail_wit_8_1.
Axiom proof_of_p096_count_up_to_entail_wit_8_2 : p096_count_up_to_entail_wit_8_2.
Axiom proof_of_p096_count_up_to_entail_wit_9_1 : p096_count_up_to_entail_wit_9_1.
Axiom proof_of_p096_count_up_to_entail_wit_9_2 : p096_count_up_to_entail_wit_9_2.
Axiom proof_of_p096_count_up_to_entail_wit_10_1 : p096_count_up_to_entail_wit_10_1.
Axiom proof_of_p096_count_up_to_entail_wit_10_2 : p096_count_up_to_entail_wit_10_2.
Axiom proof_of_p096_count_up_to_entail_wit_11_1 : p096_count_up_to_entail_wit_11_1.
Axiom proof_of_p096_count_up_to_entail_wit_11_2 : p096_count_up_to_entail_wit_11_2.
Axiom proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Axiom proof_of_p096_count_up_to_partial_solve_wit_1 : p096_count_up_to_partial_solve_wit_1.
Axiom proof_of_p096_count_up_to_partial_solve_wit_2_pure : p096_count_up_to_partial_solve_wit_2_pure.
Axiom proof_of_p096_count_up_to_partial_solve_wit_2 : p096_count_up_to_partial_solve_wit_2.
Axiom proof_of_p096_count_up_to_partial_solve_wit_3 : p096_count_up_to_partial_solve_wit_3.
Axiom proof_of_p096_count_up_to_partial_solve_wit_4 : p096_count_up_to_partial_solve_wit_4.
Axiom proof_of_p096_count_up_to_partial_solve_wit_5 : p096_count_up_to_partial_solve_wit_5.

End VC_Correct.
