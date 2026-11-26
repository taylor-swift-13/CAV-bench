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
Require Import p106_f.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p106_f -----*)

Definition p106_f_safety_wit_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p106_f_safety_wit_2 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_3 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 1)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p106_f_safety_wit_4 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((s + (i + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + (i + 1 ) )) ”
.

Definition p106_f_safety_wit_5 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_6 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_7 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((p * (i + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * (i + 1 ) )) ”
.

Definition p106_f_safety_wit_8 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_9 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_10 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (((i + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p106_f_safety_wit_11 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_12 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_13 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p106_f_safety_wit_14 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p106_f_safety_wit_15 := 
forall (n0: Z) (prefix1: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix1)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k prefix1 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix1 )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_16 := 
forall (n0: Z) (prefix1: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix1)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k prefix1 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix1 )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_entail_wit_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  EX (prefix: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (0 = (triangular (0))) ” 
  &&  “ (1 = (factorial (0))) ” 
  &&  “ ((Zlength (prefix)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg retval_2 0 0 prefix )
  **  (IntArray.undef_seg retval_2 0 n0 )
.

Definition p106_f_entail_wit_2 := 
forall (n0: Z) (prefix_2: (@list Z)) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) ,
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix_2)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 prefix_2 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix_2 )
  **  (IntArray.undef_seg data i n0 )
|--
  EX (p_addr_v: Z)  (s_addr_v: Z)  (prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ ((s + (i + 1 ) ) = (triangular ((i + 1 )))) ” 
  &&  “ ((p * (i + 1 ) ) = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (IntArray.undef_seg data i n0 )
.

Definition p106_f_entail_wit_3 := 
forall (n0: Z) (prefix_2: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v_2: Z) (p_addr_v_2: Z) ,
  “ (((i + 1 ) % ( 2 ) ) = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix_2)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 prefix_2 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v_2)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix_2 )
  **  (IntArray.undef_seg data i n0 )
|--
  EX (p_addr_v: Z)  (s_addr_v: Z)  (prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ (p = (Znth i (f_seq (n0)) 0)) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
.

Definition p106_f_entail_wit_4 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v_2: Z) (p_addr_v_2: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ (p = (Znth i (f_seq (n0)) 0)) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 prefix 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v_2)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (((data + (i * sizeof(INT) ) )) # Int  |-> p)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
|--
  EX (p_addr_v: Z)  (s_addr_v: Z)  (prefix1: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix1)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k prefix1 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix1 )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
.

Definition p106_f_entail_wit_5 := 
forall (n0: Z) (prefix_2: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v_2: Z) (p_addr_v_2: Z) ,
  “ (((i + 1 ) % ( 2 ) ) <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix_2)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 prefix_2 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v_2)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix_2 )
  **  (IntArray.undef_seg data i n0 )
|--
  EX (p_addr_v: Z)  (s_addr_v: Z)  (prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ (s = (Znth i (f_seq (n0)) 0)) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
.

Definition p106_f_entail_wit_6 := 
forall (n0: Z) (prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v_2: Z) (p_addr_v_2: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ (s = (Znth i (f_seq (n0)) 0)) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 prefix 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v_2)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i prefix )
  **  (((data + (i * sizeof(INT) ) )) # Int  |-> s)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
|--
  EX (p_addr_v: Z)  (s_addr_v: Z)  (prefix1: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix1)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k prefix1 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix1 )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
.

Definition p106_f_entail_wit_7_1 := 
forall (n0: Z) (prefix1: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix1)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth k_2 prefix1 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix1 )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
|--
  EX (prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
.

Definition p106_f_entail_wit_7_2 := 
forall (n0: Z) (prefix1: (@list Z)) (out: Z) (data: Z) (i: Z) (s: Z) (p: Z) (s_addr_v: Z) (p_addr_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix1)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth k_2 prefix1 0) = (Znth k_2 (f_seq (n0)) 0))) ”
  &&  ((( &( "s" ) )) # Int  |-> s_addr_v)
  **  ((( &( "p" ) )) # Int  |-> p_addr_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix1 )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
|--
  EX (prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (s = (triangular ((i + 1 )))) ” 
  &&  “ (p = (factorial ((i + 1 )))) ” 
  &&  “ ((Zlength (prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) prefix )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
.

Definition p106_f_return_wit_1 := 
forall (n0: Z) (prefix: (@list Z)) (p: Z) (s: Z) (i: Z) (data_2: Z) (out: Z) ,
  “ (i >= n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ” 
  &&  “ ((Zlength (prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k prefix 0) = (Znth k (f_seq (n0)) 0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data_2 0 i prefix )
  **  (IntArray.undef_seg data_2 i n0 )
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = n0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (f_seq (n0))) ” 
  &&  “ (problem_106_spec n0 output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data output_size output_l )
.

Definition p106_f_partial_solve_wit_1 := 
forall (n_pre: Z) (n0: Z) ,
  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  emp
|--
  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  emp
.

Definition p106_f_partial_solve_wit_2_pure := 
forall (n_pre: Z) (n0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p106_f_partial_solve_wit_2_aux := 
forall (n_pre: Z) (n0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n_pre)
.

Definition p106_f_partial_solve_wit_2 := p106_f_partial_solve_wit_2_pure -> p106_f_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p106_f_safety_wit_1 : p106_f_safety_wit_1.
Axiom proof_of_p106_f_safety_wit_2 : p106_f_safety_wit_2.
Axiom proof_of_p106_f_safety_wit_3 : p106_f_safety_wit_3.
Axiom proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Axiom proof_of_p106_f_safety_wit_5 : p106_f_safety_wit_5.
Axiom proof_of_p106_f_safety_wit_6 : p106_f_safety_wit_6.
Axiom proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Axiom proof_of_p106_f_safety_wit_8 : p106_f_safety_wit_8.
Axiom proof_of_p106_f_safety_wit_9 : p106_f_safety_wit_9.
Axiom proof_of_p106_f_safety_wit_10 : p106_f_safety_wit_10.
Axiom proof_of_p106_f_safety_wit_11 : p106_f_safety_wit_11.
Axiom proof_of_p106_f_safety_wit_12 : p106_f_safety_wit_12.
Axiom proof_of_p106_f_safety_wit_13 : p106_f_safety_wit_13.
Axiom proof_of_p106_f_safety_wit_14 : p106_f_safety_wit_14.
Axiom proof_of_p106_f_safety_wit_15 : p106_f_safety_wit_15.
Axiom proof_of_p106_f_safety_wit_16 : p106_f_safety_wit_16.
Axiom proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Axiom proof_of_p106_f_entail_wit_2 : p106_f_entail_wit_2.
Axiom proof_of_p106_f_entail_wit_3 : p106_f_entail_wit_3.
Axiom proof_of_p106_f_entail_wit_4 : p106_f_entail_wit_4.
Axiom proof_of_p106_f_entail_wit_5 : p106_f_entail_wit_5.
Axiom proof_of_p106_f_entail_wit_6 : p106_f_entail_wit_6.
Axiom proof_of_p106_f_entail_wit_7_1 : p106_f_entail_wit_7_1.
Axiom proof_of_p106_f_entail_wit_7_2 : p106_f_entail_wit_7_2.
Axiom proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Axiom proof_of_p106_f_partial_solve_wit_1 : p106_f_partial_solve_wit_1.
Axiom proof_of_p106_f_partial_solve_wit_2_pure : p106_f_partial_solve_wit_2_pure.
Axiom proof_of_p106_f_partial_solve_wit_2 : p106_f_partial_solve_wit_2.

End VC_Correct.
