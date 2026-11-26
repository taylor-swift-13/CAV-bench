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
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (problem_96_pre n_pre )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_2 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (problem_96_pre n_pre )) ,
  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_3 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (problem_96_pre n_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p096_count_up_to_safety_wit_4 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (n_pre > 2)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (problem_96_pre n_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p096_count_up_to_safety_wit_5 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (2 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size = (Zlength (output_l)))) (PreH10 : (output_size <= n_pre)) (PreH11 : (output_size < i)) (PreH12 : (count_up_to_state i output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_6 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (2 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size = (Zlength (output_l)))) (PreH10 : (output_size <= n_pre)) (PreH11 : (output_size = 0)) (PreH12 : (count_up_to_state i output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_7 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size = 0)) (PreH13 : (count_up_to_state i output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ False ”
.

Definition p096_count_up_to_safety_wit_8 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (output_size = 0)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_l = (@nil Z))) (PreH10 : (count_up_to_state i output_l )) ,
  (((data + (output_size * sizeof(INT)))) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_9 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (output_size = 0)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_l = (@nil Z))) (PreH10 : (count_up_to_state i output_l )) ,
  (((data + (output_size * sizeof(INT)))) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_10 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l )) ,
  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_11 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l )) ,
  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_12 := 
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j < output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
) \/
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j < output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
).

Definition p096_count_up_to_safety_wit_12_split_goal_1 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j < output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ”
.

Definition p096_count_up_to_safety_wit_12_split_goal_2 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j < output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
.

Definition p096_count_up_to_safety_wit_13 := 
(
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (output_size <= n_pre)) (PreH8 : (output_size < i)) (PreH9 : (2 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < output_size)) (PreH13 : (0 <= isp)) (PreH14 : (isp <= 1)) (PreH15 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
) \/
(
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (output_size <= n_pre)) (PreH8 : (output_size < i)) (PreH9 : (2 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < output_size)) (PreH13 : (0 <= isp)) (PreH14 : (isp <= 1)) (PreH15 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
).

Definition p096_count_up_to_safety_wit_13_split_goal_1 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (output_size <= n_pre)) (PreH8 : (output_size < i)) (PreH9 : (2 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < output_size)) (PreH13 : (0 <= isp)) (PreH14 : (isp <= 1)) (PreH15 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ”
.

Definition p096_count_up_to_safety_wit_13_split_goal_2 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (output_size <= n_pre)) (PreH8 : (output_size < i)) (PreH9 : (2 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < output_size)) (PreH13 : (0 <= isp)) (PreH14 : (isp <= 1)) (PreH15 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
.

Definition p096_count_up_to_safety_wit_14 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (output_size <= n_pre)) (PreH8 : (output_size < i)) (PreH9 : (2 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < output_size)) (PreH13 : (0 <= isp)) (PreH14 : (isp <= 1)) (PreH15 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_15 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l 0) ) ) = 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p096_count_up_to_safety_wit_16 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l 0) ) ) = 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_17 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l 0) ) ) <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p096_count_up_to_safety_wit_18 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) (PreH18 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_19 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) (PreH18 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_20 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) (PreH19 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p096_count_up_to_safety_wit_21 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) (PreH19 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p096_count_up_to_safety_wit_22 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (output_size = 0)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_l = (@nil Z))) (PreH10 : (count_up_to_state i output_l )) ,
  (((data + (output_size * sizeof(INT)))) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_23 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) (PreH18 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_24 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) (PreH19 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_25 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) (PreH18 : (isp = 0)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_safety_wit_26 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) (PreH19 : (isp = 0)) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p096_count_up_to_entail_wit_1 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (n_pre > 2)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (problem_96_pre n_pre )) ,
  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  (EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 < 2) ” 
  &&  “ (count_up_to_state 2 output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 n_pre ))
  ||
  (EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (count_up_to_state 2 output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 n_pre ))
.

Definition p096_count_up_to_entail_wit_2_1 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (@nil Z)) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  TT && emp 
|--
  “ (count_up_to_state i (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (output_l_2 = (@nil Z)) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_2_1_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (count_up_to_state i (@nil Z) )
.

Definition p096_count_up_to_entail_wit_2_1_split_goal_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p096_count_up_to_entail_wit_2_1_split_goal_3 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (output_l_2 = (@nil Z))
.

Definition p096_count_up_to_entail_wit_2_2 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size = 0)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (@nil Z)) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size = 0)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  TT && emp 
|--
  “ (count_up_to_state i (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (output_l_2 = (@nil Z)) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_2_2_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size = 0)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (count_up_to_state i (@nil Z) )
.

Definition p096_count_up_to_entail_wit_2_2_split_goal_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size = 0)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p096_count_up_to_entail_wit_2_2_split_goal_3 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size = 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size = 0)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (output_l_2 = (@nil Z))
.

Definition p096_count_up_to_entail_wit_3 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l 0 1 ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  TT && emp 
|--
  “ (prime_test_state i output_l_2 0 1 ) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (output_size <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_size <= n_pre)) (PreH12 : (output_size < i)) (PreH13 : (count_up_to_state i output_l_2 )) ,
  (prime_test_state i output_l_2 0 1 )
.

Definition p096_count_up_to_entail_wit_4 := 
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) <= (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  (IntArray.seg data 0 output_size output_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) )) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) <= (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  TT && emp 
|--
  “ ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) )) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_4_split_goal_1 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) <= (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))
.

Definition p096_count_up_to_entail_wit_5_1 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l_2 0) ) ) = 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  (IntArray.seg data 0 output_size output_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l (j + 1 ) 0 ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l_2 0) ) ) = 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  TT && emp 
|--
  “ (prime_test_state i output_l_2 (j + 1 ) 0 ) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_5_1_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l_2 0) ) ) = 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  (prime_test_state i output_l_2 (j + 1 ) 0 )
.

Definition p096_count_up_to_entail_wit_5_2 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l_2 0) ) ) <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  (IntArray.seg data 0 output_size output_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l (j + 1 ) isp ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l_2 0) ) ) <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  TT && emp 
|--
  “ (prime_test_state i output_l_2 (j + 1 ) isp ) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_5_2_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : ((i % ( (Znth (j - 0 ) output_l_2 0) ) ) <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : ((Znth (j) (output_l_2) (0)) <= (i ÷ (Znth (j) (output_l_2) (0)) ))) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) ,
  (prime_test_state i output_l_2 (j + 1 ) isp )
.

Definition p096_count_up_to_entail_wit_6_1 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (output_size = 0)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_l_2 = (@nil Z))) (PreH10 : (count_up_to_state i output_l_2 )) ,
  (((data + (output_size * sizeof(INT)))) # Int  |-> i)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((output_size + 1 ) <= n_pre) ” 
  &&  “ ((output_size + 1 ) < (i + 1 )) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (i: Z) (output_size: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (2 <= i)) (PreH8 : (i < n_pre)) (PreH9 : (output_size = 0)) (PreH10 : (output_size = (Zlength (output_l_2)))) (PreH11 : (output_l_2 = (@nil Z))) (PreH12 : (count_up_to_state i output_l_2 )) ,
  (((data + (output_size * sizeof(INT)))) # Int  |-> i)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((output_size + 1 ) <= n_pre) ” 
  &&  “ ((output_size + 1 ) < (i + 1 )) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 (output_size + 1 ) output_l )
).

Definition p096_count_up_to_entail_wit_6_2 := 
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l_2 )) (PreH17 : (prime_test_state i output_l_2 j isp )) (PreH18 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((output_size + 1 ) <= n_pre) ” 
  &&  “ ((output_size + 1 ) < (i + 1 )) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
) \/
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l_2 )) (PreH17 : (prime_test_state i output_l_2 j isp )) (PreH18 : (isp <> 0)) ,
  TT && emp 
|--
  “ (count_up_to_state (i + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (i) ((@nil Z)))))))) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_6_2_split_goal_1 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l_2 )) (PreH17 : (prime_test_state i output_l_2 j isp )) (PreH18 : (isp <> 0)) ,
  (count_up_to_state (i + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) )
.

Definition p096_count_up_to_entail_wit_6_2_split_goal_2 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l_2 )) (PreH17 : (prime_test_state i output_l_2 j isp )) (PreH18 : (isp <> 0)) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (i) ((@nil Z))))))))
.

Definition p096_count_up_to_entail_wit_6_3 := 
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((output_size + 1 ) <= n_pre) ” 
  &&  “ ((output_size + 1 ) < (i + 1 )) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
) \/
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp <> 0)) ,
  TT && emp 
|--
  “ (count_up_to_state (i + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (i) ((@nil Z)))))))) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_6_3_split_goal_1 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp <> 0)) ,
  (count_up_to_state (i + 1 ) (app (output_l_2) ((cons (i) ((@nil Z))))) )
.

Definition p096_count_up_to_entail_wit_6_3_split_goal_2 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp <> 0)) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (i) ((@nil Z))))))))
.

Definition p096_count_up_to_entail_wit_6_4 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l_2 )) (PreH17 : (prime_test_state i output_l_2 j isp )) (PreH18 : (isp = 0)) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  (EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < (i + 1 )) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre ))
  ||
  (EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre ))
.

Definition p096_count_up_to_entail_wit_6_5 := 
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp = 0)) ,
  (IntArray.seg data 0 output_size output_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < (i + 1 )) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp = 0)) ,
  TT && emp 
|--
  “ (count_up_to_state (i + 1 ) output_l_2 ) ”
  &&  emp
).

Definition p096_count_up_to_entail_wit_6_5_split_goal_1 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l_2: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l_2)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l_2 )) (PreH18 : (prime_test_state i output_l_2 j isp )) (PreH19 : (isp = 0)) ,
  (count_up_to_state (i + 1 ) output_l_2 )
.

Definition p096_count_up_to_return_wit_1 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (2 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= output_size_2)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 <= n_pre)) (PreH11 : (output_size_2 < i)) (PreH12 : (count_up_to_state i output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 n_pre )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (2 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= output_size_2)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 <= n_pre)) (PreH11 : (output_size_2 < i)) (PreH12 : (count_up_to_state i output_l_2 )) ,
  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  (IntArray.seg data_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data_2 (Zlength (output_l)) n_pre )
).

Definition p096_count_up_to_return_wit_2 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (2 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= output_size_2)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 <= n_pre)) (PreH11 : (output_size_2 = 0)) (PreH12 : (count_up_to_state i output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 output_size_2 output_l_2 )
  **  (IntArray.undef_seg data_2 output_size_2 n_pre )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (2 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= output_size_2)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 <= n_pre)) (PreH11 : (output_size_2 = 0)) (PreH12 : (count_up_to_state i output_l_2 )) ,
  (IntArray.undef_seg data_2 output_size_2 n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (output_size_2 = (Zlength (output_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  (IntArray.seg data_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data_2 (Zlength (output_l)) n_pre )
).

Definition p096_count_up_to_return_wit_3 := 
(
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (n_pre <= 2)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (problem_96_pre n_pre )) ,
  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
) \/
(
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (n_pre <= 2)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (problem_96_pre n_pre )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= n_pre) ” 
  &&  “ (problem_96_spec n_pre output_l ) ”
  &&  (IntArray.seg retval_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg retval_2 (Zlength (output_l)) n_pre )
).

Definition p096_count_up_to_partial_solve_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (problem_96_pre n_pre )) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  emp
.

Definition p096_count_up_to_partial_solve_wit_2_pure := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (problem_96_pre n_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p096_count_up_to_partial_solve_wit_2_aux := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (problem_96_pre n_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
.

Definition p096_count_up_to_partial_solve_wit_2 := p096_count_up_to_partial_solve_wit_2_pure -> p096_count_up_to_partial_solve_wit_2_aux.

Definition p096_count_up_to_partial_solve_wit_3 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (i: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (output_size = 0)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_l = (@nil Z))) (PreH10 : (count_up_to_state i output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (output_size = 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (@nil Z)) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p096_count_up_to_partial_solve_wit_4 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j < output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (((data + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) output_l 0))
  **  (IntArray.missing_i data j 0 output_size output_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_partial_solve_wit_5 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j < output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (((data + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) output_l 0))
  **  (IntArray.missing_i data j 0 output_size output_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_partial_solve_wit_6 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (i: Z) (j: Z) (isp: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (2 < n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (output_size <= n_pre)) (PreH8 : (output_size < i)) (PreH9 : (2 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < output_size)) (PreH13 : (0 <= isp)) (PreH14 : (isp <= 1)) (PreH15 : ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) ))) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ ((Znth (j) (output_l) (0)) <= (i ÷ (Znth (j) (output_l) (0)) )) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ”
  &&  (((data + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) output_l 0))
  **  (IntArray.missing_i data j 0 output_size output_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
.

Definition p096_count_up_to_partial_solve_wit_7 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : (j >= output_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (2 < n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (output_size <= n_pre)) (PreH9 : (output_size < i)) (PreH10 : (2 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= output_size)) (PreH14 : (0 <= isp)) (PreH15 : (isp <= 1)) (PreH16 : (count_up_to_state i output_l )) (PreH17 : (prime_test_state i output_l j isp )) (PreH18 : (isp <> 0)) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ (j >= output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p096_count_up_to_partial_solve_wit_8 := 
forall (n_pre: Z) (isp: Z) (j: Z) (i: Z) (output_l: (@list Z)) (output_size: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) ))) (PreH2 : (j < output_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (2 < n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (output_size <= n_pre)) (PreH10 : (output_size < i)) (PreH11 : (2 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= output_size)) (PreH15 : (0 <= isp)) (PreH16 : (isp <= 1)) (PreH17 : (count_up_to_state i output_l )) (PreH18 : (prime_test_state i output_l j isp )) (PreH19 : (isp <> 0)) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size n_pre )
|--
  “ ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) )) ” 
  &&  “ (j < output_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (2 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size <= n_pre) ” 
  &&  “ (output_size < i) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (prime_test_state i output_l j isp ) ” 
  &&  “ (isp <> 0) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n_pre )
  **  (IntArray.seg data 0 output_size output_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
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
Axiom proof_of_p096_count_up_to_safety_wit_24 : p096_count_up_to_safety_wit_24.
Axiom proof_of_p096_count_up_to_safety_wit_25 : p096_count_up_to_safety_wit_25.
Axiom proof_of_p096_count_up_to_safety_wit_26 : p096_count_up_to_safety_wit_26.
Axiom proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Axiom proof_of_p096_count_up_to_entail_wit_2_1 : p096_count_up_to_entail_wit_2_1.
Axiom proof_of_p096_count_up_to_entail_wit_2_2 : p096_count_up_to_entail_wit_2_2.
Axiom proof_of_p096_count_up_to_entail_wit_3 : p096_count_up_to_entail_wit_3.
Axiom proof_of_p096_count_up_to_entail_wit_4 : p096_count_up_to_entail_wit_4.
Axiom proof_of_p096_count_up_to_entail_wit_5_1 : p096_count_up_to_entail_wit_5_1.
Axiom proof_of_p096_count_up_to_entail_wit_5_2 : p096_count_up_to_entail_wit_5_2.
Axiom proof_of_p096_count_up_to_entail_wit_6_1 : p096_count_up_to_entail_wit_6_1.
Axiom proof_of_p096_count_up_to_entail_wit_6_2 : p096_count_up_to_entail_wit_6_2.
Axiom proof_of_p096_count_up_to_entail_wit_6_3 : p096_count_up_to_entail_wit_6_3.
Axiom proof_of_p096_count_up_to_entail_wit_6_4 : p096_count_up_to_entail_wit_6_4.
Axiom proof_of_p096_count_up_to_entail_wit_6_5 : p096_count_up_to_entail_wit_6_5.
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
Axiom proof_of_p096_count_up_to_partial_solve_wit_8 : p096_count_up_to_partial_solve_wit_8.

End VC_Correct.
