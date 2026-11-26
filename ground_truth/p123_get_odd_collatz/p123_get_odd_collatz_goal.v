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
Require Import p123_get_odd_collatz.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p123_get_odd_collatz -----*)

Definition p123_get_odd_collatz_safety_wit_1 := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (problem_123_pre n_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p123_get_odd_collatz_safety_wit_2 := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (problem_123_pre n_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1024 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1024) ”
.

Definition p123_get_odd_collatz_safety_wit_3 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (problem_123_pre n_pre )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 1024 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p123_get_odd_collatz_safety_wit_4 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (problem_123_pre n_pre )) ,
  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 1024 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p123_get_odd_collatz_safety_wit_5 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (problem_123_pre n_pre )) ,
  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg retval_2 1 1024 )
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition p123_get_odd_collatz_safety_wit_6 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (problem_123_pre n_pre )) ,
  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg retval_2 1 1024 )
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p123_get_odd_collatz_safety_wit_7 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 < output_size)) (PreH7 : (output_size <= 1024)) (PreH8 : (output_size = (Zlength (output_l)))) (PreH9 : (odd_collatz_prefix n_pre n output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p123_get_odd_collatz_safety_wit_8 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n < INT_MAX)) (PreH8 : (output_size < 1024)) (PreH9 : (0 < (n * 3 ))) (PreH10 : ((n * 3 ) <= INT_MAX)) (PreH11 : (0 < ((n * 3 ) + 1 ))) (PreH12 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH13 : (0 < output_size)) (PreH14 : (output_size <= 1024)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (odd_collatz_prefix n_pre n output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p123_get_odd_collatz_safety_wit_9 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n < INT_MAX)) (PreH8 : (output_size < 1024)) (PreH9 : (0 < (n * 3 ))) (PreH10 : ((n * 3 ) <= INT_MAX)) (PreH11 : (0 < ((n * 3 ) + 1 ))) (PreH12 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH13 : (0 < output_size)) (PreH14 : (output_size <= 1024)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (odd_collatz_prefix n_pre n output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p123_get_odd_collatz_safety_wit_10 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n < INT_MAX)) (PreH8 : (output_size < 1024)) (PreH9 : (0 < (n * 3 ))) (PreH10 : ((n * 3 ) <= INT_MAX)) (PreH11 : (0 < ((n * 3 ) + 1 ))) (PreH12 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH13 : (0 < output_size)) (PreH14 : (output_size <= 1024)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (odd_collatz_prefix n_pre n output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p123_get_odd_collatz_safety_wit_11 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l)))) (PreH14 : (odd_collatz_prefix n_pre n output_l )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (n) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) 1024 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p123_get_odd_collatz_safety_wit_12 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (((n * 3 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n * 3 ) + 1 )) ”
.

Definition p123_get_odd_collatz_safety_wit_13 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ ((n * 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * 3 )) ”
.

Definition p123_get_odd_collatz_safety_wit_14 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p123_get_odd_collatz_safety_wit_15 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p123_get_odd_collatz_safety_wit_16 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (odd_collatz_prefix n_pre n output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p123_get_odd_collatz_safety_wit_17 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (odd_collatz_prefix n_pre n output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p123_get_odd_collatz_safety_wit_18 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size)) (PreH5 : (output_size <= 1024)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (odd_collatz_prefix n_pre 1 output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "n" ) )) # Int  |-> 1)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (1024 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1024) ”
.

Definition p123_get_odd_collatz_safety_wit_19 := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size)) (PreH5 : (output_size <= 1024)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (odd_collatz_prefix n_pre 1 output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "n" ) )) # Int  |-> 1)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p123_get_odd_collatz_entail_wit_1 := 
(
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (problem_123_pre n_pre )) ,
  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg retval_2 1 1024 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < (0 + 1 )) ” 
  &&  “ ((0 + 1 ) <= 1024) ” 
  &&  “ ((0 + 1 ) = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre n_pre output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 (0 + 1 ) output_l )
  **  (IntArray.undef_seg retval_2 (0 + 1 ) 1024 )
) \/
(
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (problem_123_pre n_pre )) ,
  (((retval_2 + (0 * sizeof(INT)))) # Int  |-> 1)
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < (0 + 1 )) ” 
  &&  “ ((0 + 1 ) <= 1024) ” 
  &&  “ ((0 + 1 ) = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre n_pre output_l ) ”
  &&  (IntArray.seg retval_2 0 (0 + 1 ) output_l )
).

Definition p123_get_odd_collatz_entail_wit_2 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (0 < output_size)) (PreH8 : (output_size <= 1024)) (PreH9 : (output_size = (Zlength (output_l_2)))) (PreH10 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  EX (output_l: (@list Z)) ,
  “ (n <> 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (output_size < 1024) ” 
  &&  “ (0 < (n * 3 )) ” 
  &&  “ ((n * 3 ) <= INT_MAX) ” 
  &&  “ (0 < ((n * 3 ) + 1 )) ” 
  &&  “ (((n * 3 ) + 1 ) < INT_MAX) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre n output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (0 < output_size)) (PreH8 : (output_size <= 1024)) (PreH9 : (output_size = (Zlength (output_l_2)))) (PreH10 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  TT && emp 
|--
  “ (((n * 3 ) + 1 ) < INT_MAX) ” 
  &&  “ ((n * 3 ) <= INT_MAX) ” 
  &&  “ (output_size < 1024) ”
  &&  emp
).

Definition p123_get_odd_collatz_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (0 < output_size)) (PreH8 : (output_size <= 1024)) (PreH9 : (output_size = (Zlength (output_l_2)))) (PreH10 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (((n * 3 ) + 1 ) < INT_MAX)
.

Definition p123_get_odd_collatz_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (0 < output_size)) (PreH8 : (output_size <= 1024)) (PreH9 : (output_size = (Zlength (output_l_2)))) (PreH10 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((n * 3 ) <= INT_MAX)
.

Definition p123_get_odd_collatz_entail_wit_2_split_goal_3 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (n <> 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (0 < output_size)) (PreH8 : (output_size <= 1024)) (PreH9 : (output_size = (Zlength (output_l_2)))) (PreH10 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (output_size < 1024)
.

Definition p123_get_odd_collatz_entail_wit_3 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) = 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  EX (output_l: (@list Z)) ,
  “ (n <> 1) ” 
  &&  “ ((n % ( 2 ) ) = 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (INT_MIN <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (output_size < 1024) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre n output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
.

Definition p123_get_odd_collatz_entail_wit_4 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l_2)))) (PreH14 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons (n) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) 1024 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (n <> 1) ” 
  &&  “ ((n % ( 2 ) ) = 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (INT_MIN <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < (n * 3 )) ” 
  &&  “ ((n * 3 ) <= INT_MAX) ” 
  &&  “ (0 < ((n * 3 ) + 1 )) ” 
  &&  “ (((n * 3 ) + 1 ) < INT_MAX) ” 
  &&  “ (0 < (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= 1024) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) 1024 )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l_2)))) (PreH14 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  TT && emp 
|--
  “ (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) (app (output_l_2) ((cons (n) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (n) ((@nil Z)))))))) ” 
  &&  “ (((n * 3 ) + 1 ) < INT_MAX) ” 
  &&  “ ((n * 3 ) <= INT_MAX) ”
  &&  emp
).

Definition p123_get_odd_collatz_entail_wit_4_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l_2)))) (PreH14 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) (app (output_l_2) ((cons (n) ((@nil Z))))) )
.

Definition p123_get_odd_collatz_entail_wit_4_split_goal_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l_2)))) (PreH14 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons (n) ((@nil Z))))))))
.

Definition p123_get_odd_collatz_entail_wit_4_split_goal_3 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l_2)))) (PreH14 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (((n * 3 ) + 1 ) < INT_MAX)
.

Definition p123_get_odd_collatz_entail_wit_4_split_goal_4 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l_2)))) (PreH14 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((n * 3 ) <= INT_MAX)
.

Definition p123_get_odd_collatz_entail_wit_5_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < ((n * 3 ) + 1 )) ” 
  &&  “ (((n * 3 ) + 1 ) < INT_MAX) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre ((n * 3 ) + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
.

Definition p123_get_odd_collatz_entail_wit_5_2 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < (n ÷ 2 )) ” 
  &&  “ ((n ÷ 2 ) < INT_MAX) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre (n ÷ 2 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  TT && emp 
|--
  “ (odd_collatz_prefix n_pre (n ÷ 2 ) output_l_2 ) ” 
  &&  “ ((n ÷ 2 ) < INT_MAX) ” 
  &&  “ (0 < (n ÷ 2 )) ”
  &&  emp
).

Definition p123_get_odd_collatz_entail_wit_5_2_split_goal_1 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (odd_collatz_prefix n_pre (n ÷ 2 ) output_l_2 )
.

Definition p123_get_odd_collatz_entail_wit_5_2_split_goal_2 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((n ÷ 2 ) < INT_MAX)
.

Definition p123_get_odd_collatz_entail_wit_5_2_split_goal_3 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : ((n % ( 2 ) ) <> 1)) (PreH2 : (n <> 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (0 < n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (n < INT_MAX)) (PreH9 : (output_size < 1024)) (PreH10 : (0 < (n * 3 ))) (PreH11 : ((n * 3 ) <= INT_MAX)) (PreH12 : (0 < ((n * 3 ) + 1 ))) (PreH13 : (((n * 3 ) + 1 ) < INT_MAX)) (PreH14 : (0 < output_size)) (PreH15 : (output_size <= 1024)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  (0 < (n ÷ 2 ))
.

Definition p123_get_odd_collatz_entail_wit_6 := 
forall (n_pre: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (n = 1)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (problem_123_pre n_pre )) (PreH5 : (0 < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (0 < output_size)) (PreH8 : (output_size <= 1024)) (PreH9 : (output_size = (Zlength (output_l_2)))) (PreH10 : (odd_collatz_prefix n_pre n output_l_2 )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre 1 output_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> 1)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
.

Definition p123_get_odd_collatz_entail_wit_7 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (output_size = (Zlength (sorted_l_2)))) (PreH2 : (1024 = (Zlength (sorted_full_l)))) (PreH3 : (0 <= output_size)) (PreH4 : (output_size <= 1024)) (PreH5 : (0 <= 1024)) (PreH6 : (1024 < INT_MAX)) (PreH7 : ((sublist (0) (output_size) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation output_l_2 sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (problem_123_pre n_pre )) (PreH13 : (0 < output_size)) (PreH14 : (output_size <= 1024)) (PreH15 : (output_size = (Zlength (output_l_2)))) (PreH16 : (odd_collatz_prefix n_pre 1 output_l_2 )) ,
  (IntArray.full data 1024 sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (data_l: (@list Z))  (sorted_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size = (Zlength (sorted_l))) ” 
  &&  “ (1024 = (Zlength (data_l))) ” 
  &&  “ ((sublist (0) (output_size) (data_l)) = sorted_l) ” 
  &&  “ (odd_collatz_prefix n_pre 1 output_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation output_l sorted_l ) ” 
  &&  “ (problem_123_spec n_pre sorted_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full data 1024 data_l )
) \/
(
forall (n_pre: Z) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (output_size = (Zlength (sorted_l_2)))) (PreH2 : (1024 = (Zlength (sorted_full_l)))) (PreH3 : (0 <= output_size)) (PreH4 : (output_size <= 1024)) (PreH5 : (0 <= 1024)) (PreH6 : (1024 < INT_MAX)) (PreH7 : ((sublist (0) (output_size) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation output_l_2 sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (problem_123_pre n_pre )) (PreH13 : (0 < output_size)) (PreH14 : (output_size <= 1024)) (PreH15 : (output_size = (Zlength (output_l_2)))) (PreH16 : (odd_collatz_prefix n_pre 1 output_l_2 )) ,
  TT && emp 
|--
  EX (output_l: (@list Z)) ,
  “ ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l)))) <= 1024) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l)))) = (Zlength (output_l))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l)))) = (Zlength ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l))))) ” 
  &&  “ (odd_collatz_prefix n_pre 1 output_l ) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l)) ) ” 
  &&  “ (Permutation output_l (sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l)) ) ” 
  &&  “ (problem_123_spec n_pre (sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l)) ) ”
  &&  emp
).

Definition p123_get_odd_collatz_return_wit_1 := 
(
forall (n_pre: Z) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.full data_2 1024 data_l_2 )
|--
  EX (data_l: (@list Z))  (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (1024 = (Zlength (data_l))) ” 
  &&  “ ((sublist (0) (output_size) (data_l)) = output_l) ” 
  &&  “ (problem_123_spec n_pre output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data 1024 data_l )
) \/
(
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  TT && emp 
|--
  “ (problem_123_spec n_pre (sublist (0) ((Zlength (output_l))) (data_l_2)) ) ” 
  &&  “ ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) (data_l_2)) = (sublist (0) ((Zlength (output_l))) (data_l_2))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))) <= 1024) ” 
  &&  “ (0 < (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ”
  &&  emp
).

Definition p123_get_odd_collatz_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  (problem_123_spec n_pre (sublist (0) ((Zlength (output_l))) (data_l_2)) )
.

Definition p123_get_odd_collatz_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) (data_l_2)) = (sublist (0) ((Zlength (output_l))) (data_l_2)))
.

Definition p123_get_odd_collatz_return_wit_1_split_goal_3 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))) <= 1024)
.

Definition p123_get_odd_collatz_return_wit_1_split_goal_4 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  (0 < (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p123_get_odd_collatz_return_wit_1_split_goal_5 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p123_get_odd_collatz_return_wit_1_split_goal_6 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p123_get_odd_collatz_return_wit_1_split_goal_7 := 
forall (n_pre: Z) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size_2)) (PreH5 : (output_size_2 <= 1024)) (PreH6 : (output_size_2 = (Zlength (output_l_2)))) (PreH7 : (output_size_2 = (Zlength (sorted_l)))) (PreH8 : (1024 = (Zlength (data_l_2)))) (PreH9 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH10 : (odd_collatz_prefix n_pre 1 output_l_2 )) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : (Permutation output_l_2 sorted_l )) (PreH13 : (problem_123_spec n_pre sorted_l )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p123_get_odd_collatz_partial_solve_wit_1 := 
forall (n_pre: Z) (PreH1 : (problem_123_pre n_pre )) ,
  TT && emp 
|--
  “ (problem_123_pre n_pre ) ”
  &&  emp
.

Definition p123_get_odd_collatz_partial_solve_wit_2_pure := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (problem_123_pre n_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1024 >= 0) ” 
  &&  “ (1024 < INT_MAX) ”
.

Definition p123_get_odd_collatz_partial_solve_wit_2_aux := 
forall (n_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (problem_123_pre n_pre )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1024 >= 0) ” 
  &&  “ (1024 < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p123_get_odd_collatz_partial_solve_wit_2 := p123_get_odd_collatz_partial_solve_wit_2_pure -> p123_get_odd_collatz_partial_solve_wit_2_aux.

Definition p123_get_odd_collatz_partial_solve_wit_3 := 
forall (n_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (problem_123_pre n_pre )) ,
  (IntArray.undef_full retval_2 1024 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ”
  &&  (((retval_2 + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg retval_2 1 1024 )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p123_get_odd_collatz_partial_solve_wit_4 := 
forall (n_pre: Z) (output_l: (@list Z)) (n: Z) (out: Z) (data: Z) (output_size: Z) (PreH1 : (n <> 1)) (PreH2 : ((n % ( 2 ) ) = 1)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (problem_123_pre n_pre )) (PreH6 : (INT_MIN <= n)) (PreH7 : (0 < n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n < INT_MAX)) (PreH10 : (output_size < 1024)) (PreH11 : (0 < output_size)) (PreH12 : (output_size <= 1024)) (PreH13 : (output_size = (Zlength (output_l)))) (PreH14 : (odd_collatz_prefix n_pre n output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (n <> 1) ” 
  &&  “ ((n % ( 2 ) ) = 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (INT_MIN <= n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (output_size < 1024) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre n output_l ) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) 1024 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p123_get_odd_collatz_partial_solve_wit_5_pure := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size)) (PreH5 : (output_size <= 1024)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (odd_collatz_prefix n_pre 1 output_l )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "n" ) )) # Int  |-> 1)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (0 <= 1024) ” 
  &&  “ (1024 < INT_MAX) ”
.

Definition p123_get_odd_collatz_partial_solve_wit_5_aux := 
forall (n_pre: Z) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (problem_123_pre n_pre )) (PreH4 : (0 < output_size)) (PreH5 : (output_size <= 1024)) (PreH6 : (output_size = (Zlength (output_l)))) (PreH7 : (odd_collatz_prefix n_pre 1 output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (0 <= 1024) ” 
  &&  “ (1024 < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (problem_123_pre n_pre ) ” 
  &&  “ (0 < output_size) ” 
  &&  “ (output_size <= 1024) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (odd_collatz_prefix n_pre 1 output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size 1024 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p123_get_odd_collatz_partial_solve_wit_5 := p123_get_odd_collatz_partial_solve_wit_5_pure -> p123_get_odd_collatz_partial_solve_wit_5_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p123_get_odd_collatz_safety_wit_1 : p123_get_odd_collatz_safety_wit_1.
Axiom proof_of_p123_get_odd_collatz_safety_wit_2 : p123_get_odd_collatz_safety_wit_2.
Axiom proof_of_p123_get_odd_collatz_safety_wit_3 : p123_get_odd_collatz_safety_wit_3.
Axiom proof_of_p123_get_odd_collatz_safety_wit_4 : p123_get_odd_collatz_safety_wit_4.
Axiom proof_of_p123_get_odd_collatz_safety_wit_5 : p123_get_odd_collatz_safety_wit_5.
Axiom proof_of_p123_get_odd_collatz_safety_wit_6 : p123_get_odd_collatz_safety_wit_6.
Axiom proof_of_p123_get_odd_collatz_safety_wit_7 : p123_get_odd_collatz_safety_wit_7.
Axiom proof_of_p123_get_odd_collatz_safety_wit_8 : p123_get_odd_collatz_safety_wit_8.
Axiom proof_of_p123_get_odd_collatz_safety_wit_9 : p123_get_odd_collatz_safety_wit_9.
Axiom proof_of_p123_get_odd_collatz_safety_wit_10 : p123_get_odd_collatz_safety_wit_10.
Axiom proof_of_p123_get_odd_collatz_safety_wit_11 : p123_get_odd_collatz_safety_wit_11.
Axiom proof_of_p123_get_odd_collatz_safety_wit_12 : p123_get_odd_collatz_safety_wit_12.
Axiom proof_of_p123_get_odd_collatz_safety_wit_13 : p123_get_odd_collatz_safety_wit_13.
Axiom proof_of_p123_get_odd_collatz_safety_wit_14 : p123_get_odd_collatz_safety_wit_14.
Axiom proof_of_p123_get_odd_collatz_safety_wit_15 : p123_get_odd_collatz_safety_wit_15.
Axiom proof_of_p123_get_odd_collatz_safety_wit_16 : p123_get_odd_collatz_safety_wit_16.
Axiom proof_of_p123_get_odd_collatz_safety_wit_17 : p123_get_odd_collatz_safety_wit_17.
Axiom proof_of_p123_get_odd_collatz_safety_wit_18 : p123_get_odd_collatz_safety_wit_18.
Axiom proof_of_p123_get_odd_collatz_safety_wit_19 : p123_get_odd_collatz_safety_wit_19.
Axiom proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Axiom proof_of_p123_get_odd_collatz_entail_wit_2 : p123_get_odd_collatz_entail_wit_2.
Axiom proof_of_p123_get_odd_collatz_entail_wit_3 : p123_get_odd_collatz_entail_wit_3.
Axiom proof_of_p123_get_odd_collatz_entail_wit_4 : p123_get_odd_collatz_entail_wit_4.
Axiom proof_of_p123_get_odd_collatz_entail_wit_5_1 : p123_get_odd_collatz_entail_wit_5_1.
Axiom proof_of_p123_get_odd_collatz_entail_wit_5_2 : p123_get_odd_collatz_entail_wit_5_2.
Axiom proof_of_p123_get_odd_collatz_entail_wit_6 : p123_get_odd_collatz_entail_wit_6.
Axiom proof_of_p123_get_odd_collatz_entail_wit_7 : p123_get_odd_collatz_entail_wit_7.
Axiom proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_1 : p123_get_odd_collatz_partial_solve_wit_1.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_2_pure : p123_get_odd_collatz_partial_solve_wit_2_pure.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_2 : p123_get_odd_collatz_partial_solve_wit_2.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_3 : p123_get_odd_collatz_partial_solve_wit_3.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_4 : p123_get_odd_collatz_partial_solve_wit_4.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_5_pure : p123_get_odd_collatz_partial_solve_wit_5_pure.
Axiom proof_of_p123_get_odd_collatz_partial_solve_wit_5 : p123_get_odd_collatz_partial_solve_wit_5.

End VC_Correct.
