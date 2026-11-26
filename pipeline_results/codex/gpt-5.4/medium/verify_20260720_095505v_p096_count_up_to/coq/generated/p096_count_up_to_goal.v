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
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p096_count_up_to -----*)

Definition p096_count_up_to_safety_wit_1 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "output_size" ) )) # Int  |->_)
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
  &&  ((( &( "output_size" ) )) # Int  |-> 0)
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
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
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
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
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
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_6 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_7 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ False ”
.

Definition p096_count_up_to_safety_wit_8 := 
forall (out_data: Z) (d_v: Z) (output_size: Z) (i: Z) (n: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (nil) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_9 := 
forall (out_data: Z) (d_v: Z) (output_size: Z) (i: Z) (n: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (nil) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_10 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_11 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_12 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_13 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_14 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_15 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) primes 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <> 0) ”
.

Definition p096_count_up_to_safety_wit_16 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) primes 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <> 0) ”
.

Definition p096_count_up_to_safety_wit_17 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_18 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes 0) ) ) = 0) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_19 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes 0) ) ) <> 0) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_20 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes 0) ) ) <> 0) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_21 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes 0) ) ) = 0) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_22 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes 0) ) ) = 0) ” 
  &&  “ ((Znth (j - 0 ) primes 0) <= (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_23 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_24 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_25 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_26 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_27 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) > (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_28 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) > (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_29 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp = 0) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_30 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp = 0) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_31 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) > (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp = 0) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_32 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) > (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_33 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_34 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (d_v: Z) (out_data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (primes) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_35 := 
forall (out_data: Z) (d_v: Z) (output_size: Z) (i: Z) (n: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  (IntArray.seg out_data 0 (output_size + 1 ) (app (nil) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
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
  &&  ((( &( "d" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (primes: (@list Z))  (d_v: Z)  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (2 = 2) ” 
  &&  “ ((Zlength (primes)) = 0) ” 
  &&  “ (p096_prime_list_below 2 primes ) ”
  &&  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 0 primes )
  **  (IntArray.undef_seg out_data 0 n_pre ))
  ||
  (EX (primes: (@list Z))  (d_v: Z)  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <> 0) ” 
  &&  “ ((Zlength (primes)) = 0) ” 
  &&  “ (p096_prime_list_below 2 primes ) ”
  &&  ((( &( "d" ) )) # Int  |-> d_v)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 0 primes )
  **  (IntArray.undef_seg out_data 0 n_pre ))
.

Definition p096_count_up_to_entail_wit_2 := 
forall (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data_2 0 output_size primes )
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  EX (out_data: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size nil )
  **  (IntArray.undef_seg out_data output_size n )
.

Definition p096_count_up_to_entail_wit_3_1 := 
forall (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) (k_2: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  EX (checked: (@list Z))  (unchecked: (@list Z))  (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
.

Definition p096_count_up_to_entail_wit_3_2 := 
forall (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) (k_2: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  EX (checked: (@list Z))  (unchecked: (@list Z))  (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
.

Definition p096_count_up_to_entail_wit_4_1 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked_2: (@list Z)) (unchecked_2: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes_2 0) ) ) = 0) ” 
  &&  “ ((Znth (j - 0 ) primes_2 0) <= (i ÷ (Znth (j - 0 ) primes_2 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes_2 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked_2) (unchecked_2))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked_2)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked_2) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked_2) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  EX (checked: (@list Z))  (unchecked: (@list Z))  (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = (j + 1 )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((0 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((0 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (j + 1 ))) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
.

Definition p096_count_up_to_entail_wit_4_2 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked_2: (@list Z)) (unchecked_2: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ ((i % ( (Znth (j - 0 ) primes_2 0) ) ) <> 0) ” 
  &&  “ ((Znth (j - 0 ) primes_2 0) <= (i ÷ (Znth (j - 0 ) primes_2 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes_2 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked_2) (unchecked_2))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked_2)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked_2) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked_2) (1)) ) ) = 0))) ”
  &&  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  EX (checked: (@list Z))  (unchecked: (@list Z))  (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = (j + 1 )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (j + 1 ))) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
.

Definition p096_count_up_to_entail_wit_5_1 := 
forall (out_data_2: Z) (output_size: Z) (i: Z) (n: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  (IntArray.seg out_data_2 0 (output_size + 1 ) (app (nil) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data_2 (output_size + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) <> 0) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
.

Definition p096_count_up_to_entail_wit_5_2 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data_2 0 (output_size + 1 ) (app (primes_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data_2 (output_size + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) <> 0) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
.

Definition p096_count_up_to_entail_wit_5_3 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes_2 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data_2 0 (output_size + 1 ) (app (primes_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data_2 (output_size + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) <> 0) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
.

Definition p096_count_up_to_entail_wit_5_4 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes_2 0) > (i ÷ (Znth (j - 0 ) primes_2 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes_2 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data_2 0 (output_size + 1 ) (app (primes_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg out_data_2 (output_size + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) < INT_MAX) ” 
  &&  “ ((output_size + 1 ) <> 0) ” 
  &&  “ ((Zlength (primes)) = (output_size + 1 )) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 (output_size + 1 ) primes )
  **  (IntArray.undef_seg out_data (output_size + 1 ) n ))
.

Definition p096_count_up_to_entail_wit_5_5 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes_2 0) > (i ÷ (Znth (j - 0 ) primes_2 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes_2 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp = 0) ”
  &&  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n ))
.

Definition p096_count_up_to_entail_wit_5_6 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes_2 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp = 0) ”
  &&  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n ))
.

Definition p096_count_up_to_entail_wit_5_7 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes_2 = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ ((i + 1 ) = 2) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n ))
  ||
  (EX (primes: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size < n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ (p096_prime_list_below (i + 1 ) primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n ))
.

Definition p096_count_up_to_return_wit_1 := 
forall (n_pre: Z) (primes: (@list Z)) (out_size: Z) (out_data: Z) (retval: Z) (retval_2: Z) ,
  “ (n_pre <= 2) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (retval <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n_pre) ” 
  &&  “ ((Zlength (primes)) = out_size) ” 
  &&  “ (p096_prime_list_below n_pre primes ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full out_data out_size primes )
  **  (IntArray.undef_seg out_data out_size n_pre )
.

Definition p096_count_up_to_return_wit_2 := 
forall (n_pre: Z) (primes: (@list Z)) (out_size: Z) (out_data: Z) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ (i >= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size <> 0) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n_pre) ” 
  &&  “ ((Zlength (primes)) = out_size) ” 
  &&  “ (p096_prime_list_below n_pre primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full out_data out_size primes )
  **  (IntArray.undef_seg out_data out_size n_pre )
.

Definition p096_count_up_to_return_wit_3 := 
forall (n_pre: Z) (primes: (@list Z)) (out_size: Z) (out_data: Z) (primes_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data_2: Z) (out: Z) ,
  “ (i >= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (i = 2) ” 
  &&  “ ((Zlength (primes_2)) = output_size) ” 
  &&  “ (p096_prime_list_below i primes_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg out_data_2 0 output_size primes_2 )
  **  (IntArray.undef_seg out_data_2 output_size n )
|--
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n_pre) ” 
  &&  “ ((Zlength (primes)) = out_size) ” 
  &&  “ (p096_prime_list_below n_pre primes ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full out_data out_size primes )
  **  (IntArray.undef_seg out_data out_size n_pre )
.

Definition p096_count_up_to_partial_solve_wit_1 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  emp
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  emp
.

Definition p096_count_up_to_partial_solve_wit_2_pure := 
forall (n_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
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
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p096_count_up_to_partial_solve_wit_2 := p096_count_up_to_partial_solve_wit_2_pure -> p096_count_up_to_partial_solve_wit_2_aux.

Definition p096_count_up_to_partial_solve_wit_3 := 
forall (out_data: Z) (output_size: Z) (i: Z) (n: Z) (out: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size nil )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (output_size = 0) ” 
  &&  “ (i = 2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size < n) ”
  &&  (((out_data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size nil )
.

Definition p096_count_up_to_partial_solve_wit_4 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ”
  &&  (((out_data + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) primes 0))
  **  (IntArray.missing_i out_data j 0 output_size primes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
.

Definition p096_count_up_to_partial_solve_wit_5 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) > (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((Znth (j - 0 ) primes 0) > (i ÷ (Znth (j - 0 ) primes 0) )) ” 
  &&  “ ((Znth (j - 0 ) primes 0) > 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (((out_data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  (IntArray.seg out_data 0 output_size primes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p096_count_up_to_partial_solve_wit_6 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ ((Znth (j - 0 ) primes 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (IntArray.seg out_data 0 output_size primes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ ((Znth (j - 0 ) primes 0) <= 0) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (((out_data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  (IntArray.seg out_data 0 output_size primes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p096_count_up_to_partial_solve_wit_7 := 
forall (k_2: Z) (isp: Z) (j: Z) (checked: (@list Z)) (unchecked: (@list Z)) (primes: (@list Z)) (output_size: Z) (n: Z) (i: Z) (out_data: Z) (out: Z) ,
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
  **  (IntArray.undef_seg out_data output_size n )
|--
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size < n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (primes = (app (checked) (unchecked))) ” 
  &&  “ ((Zlength (primes)) = output_size) ” 
  &&  “ ((Zlength (checked)) = j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (p096_prime_list_below i primes ) ” 
  &&  “ ((isp = 1) -> forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((i % ( (Znth (k) (checked) (1)) ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) /\ ((i % ( (Znth (k_2) (checked) (1)) ) ) = 0))) ” 
  &&  “ (isp <> 0) ”
  &&  (((out_data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_data (output_size + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg out_data 0 output_size primes )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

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
Axiom proof_of_p096_count_up_to_safety_wit_24 : p096_count_up_to_safety_wit_24.
Axiom proof_of_p096_count_up_to_safety_wit_25 : p096_count_up_to_safety_wit_25.
Axiom proof_of_p096_count_up_to_safety_wit_26 : p096_count_up_to_safety_wit_26.
Axiom proof_of_p096_count_up_to_safety_wit_27 : p096_count_up_to_safety_wit_27.
Axiom proof_of_p096_count_up_to_safety_wit_28 : p096_count_up_to_safety_wit_28.
Axiom proof_of_p096_count_up_to_safety_wit_29 : p096_count_up_to_safety_wit_29.
Axiom proof_of_p096_count_up_to_safety_wit_30 : p096_count_up_to_safety_wit_30.
Axiom proof_of_p096_count_up_to_safety_wit_31 : p096_count_up_to_safety_wit_31.
Axiom proof_of_p096_count_up_to_safety_wit_32 : p096_count_up_to_safety_wit_32.
Axiom proof_of_p096_count_up_to_safety_wit_33 : p096_count_up_to_safety_wit_33.
Axiom proof_of_p096_count_up_to_safety_wit_34 : p096_count_up_to_safety_wit_34.
Axiom proof_of_p096_count_up_to_safety_wit_35 : p096_count_up_to_safety_wit_35.
Axiom proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Axiom proof_of_p096_count_up_to_entail_wit_2 : p096_count_up_to_entail_wit_2.
Axiom proof_of_p096_count_up_to_entail_wit_3_1 : p096_count_up_to_entail_wit_3_1.
Axiom proof_of_p096_count_up_to_entail_wit_3_2 : p096_count_up_to_entail_wit_3_2.
Axiom proof_of_p096_count_up_to_entail_wit_4_1 : p096_count_up_to_entail_wit_4_1.
Axiom proof_of_p096_count_up_to_entail_wit_4_2 : p096_count_up_to_entail_wit_4_2.
Axiom proof_of_p096_count_up_to_entail_wit_5_1 : p096_count_up_to_entail_wit_5_1.
Axiom proof_of_p096_count_up_to_entail_wit_5_2 : p096_count_up_to_entail_wit_5_2.
Axiom proof_of_p096_count_up_to_entail_wit_5_3 : p096_count_up_to_entail_wit_5_3.
Axiom proof_of_p096_count_up_to_entail_wit_5_4 : p096_count_up_to_entail_wit_5_4.
Axiom proof_of_p096_count_up_to_entail_wit_5_5 : p096_count_up_to_entail_wit_5_5.
Axiom proof_of_p096_count_up_to_entail_wit_5_6 : p096_count_up_to_entail_wit_5_6.
Axiom proof_of_p096_count_up_to_entail_wit_5_7 : p096_count_up_to_entail_wit_5_7.
Axiom proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Axiom proof_of_p096_count_up_to_return_wit_2 : p096_count_up_to_return_wit_2.
Axiom proof_of_p096_count_up_to_return_wit_3 : p096_count_up_to_return_wit_3.
Axiom proof_of_p096_count_up_to_partial_solve_wit_1 : p096_count_up_to_partial_solve_wit_1.
Axiom proof_of_p096_count_up_to_partial_solve_wit_2_pure : p096_count_up_to_partial_solve_wit_2_pure.
Axiom proof_of_p096_count_up_to_partial_solve_wit_2 : p096_count_up_to_partial_solve_wit_2.
Axiom proof_of_p096_count_up_to_partial_solve_wit_3 : p096_count_up_to_partial_solve_wit_3.
Axiom proof_of_p096_count_up_to_partial_solve_wit_4 : p096_count_up_to_partial_solve_wit_4.
Axiom proof_of_p096_count_up_to_partial_solve_wit_5 : p096_count_up_to_partial_solve_wit_5.
Axiom proof_of_p096_count_up_to_partial_solve_wit_6 : p096_count_up_to_partial_solve_wit_6.
Axiom proof_of_p096_count_up_to_partial_solve_wit_7 : p096_count_up_to_partial_solve_wit_7.

End VC_Correct.
