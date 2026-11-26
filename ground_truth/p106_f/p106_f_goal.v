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
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p106_f_safety_wit_2 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_3 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 1)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p106_f_safety_wit_4 := 
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((s + (i + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + (i + 1 ) )) ”
) \/
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((s + (i + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + (i + 1 ) )) ”
).

Definition p106_f_safety_wit_4_split_goal_1 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((s + (i + 1 ) ) <= INT_MAX) ”
.

Definition p106_f_safety_wit_4_split_goal_2 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((INT_MIN) <= (s + (i + 1 ) )) ”
.

Definition p106_f_safety_wit_5 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_6 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_7 := 
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((p * (i + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * (i + 1 ) )) ”
) \/
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((p * (i + 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * (i + 1 ) )) ”
).

Definition p106_f_safety_wit_7_split_goal_1 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((p * (i + 1 ) ) <= INT_MAX) ”
.

Definition p106_f_safety_wit_7_split_goal_2 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((INT_MIN) <= (p * (i + 1 ) )) ”
.

Definition p106_f_safety_wit_8 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_9 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_10 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (((i + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p106_f_safety_wit_11 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_12 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p106_f_safety_wit_13 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p106_f_safety_wit_14 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p106_f_safety_wit_15 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((p * (i + 1 ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_safety_wit_16 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((s + (i + 1 ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (i + 1 ) ))
  **  ((( &( "p" ) )) # Int  |-> (p * (i + 1 ) ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p106_f_entail_wit_1 := 
(
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ ((Zlength ((f_seq (n0)))) = n0) ” 
  &&  “ (0 = (triangular (0))) ” 
  &&  “ (1 = (factorial (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg retval_2 0 0 (sublist (0) (0) ((f_seq (n0)))) )
  **  (IntArray.undef_seg retval_2 0 n0 )
) \/
(
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ (1 = (factorial (0))) ” 
  &&  “ (0 = (triangular (0))) ” 
  &&  “ ((Zlength ((f_seq (n_pre)))) = n_pre) ” 
  &&  “ ((sublist (0) (0) ((f_seq (n_pre)))) = (@nil Z)) ”
  &&  (IntArray.undef_seg retval_2 0 n0 )
).

Definition p106_f_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ (1 = (factorial (0))) ”
.

Definition p106_f_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ (0 = (triangular (0))) ”
.

Definition p106_f_entail_wit_1_split_goal_3 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ ((Zlength ((f_seq (n_pre)))) = n_pre) ”
.

Definition p106_f_entail_wit_1_split_goal_4 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ ((sublist (0) (0) ((f_seq (n_pre)))) = (@nil Z)) ”
.

Definition p106_f_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_106_pre n0 )) (PreH7 : (f_seq_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  (IntArray.undef_seg retval_2 0 n0 )
.

Definition p106_f_entail_wit_2_1 := 
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((p * (i + 1 ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ ((Zlength ((f_seq (n0)))) = n0) ” 
  &&  “ ((s + (i + 1 ) ) = (triangular ((i + 1 )))) ” 
  &&  “ ((p * (i + 1 ) ) = (factorial ((i + 1 )))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) (sublist (0) ((i + 1 )) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
) \/
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  TT && emp 
|--
  “ ((p * (i + 1 ) ) = (factorial ((i + 1 )))) ” 
  &&  “ ((s + (i + 1 ) ) = (triangular ((i + 1 )))) ” 
  &&  “ ((app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((p * (i + 1 ) )) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((f_seq (n0))))) ”
  &&  emp
).

Definition p106_f_entail_wit_2_1_split_goal_1 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((p * (i + 1 ) ) = (factorial ((i + 1 ))))
.

Definition p106_f_entail_wit_2_1_split_goal_2 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((s + (i + 1 ) ) = (triangular ((i + 1 ))))
.

Definition p106_f_entail_wit_2_1_split_goal_3 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((p * (i + 1 ) )) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((f_seq (n0)))))
.

Definition p106_f_entail_wit_2_2 := 
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((s + (i + 1 ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ ((Zlength ((f_seq (n0)))) = n0) ” 
  &&  “ ((s + (i + 1 ) ) = (triangular ((i + 1 )))) ” 
  &&  “ ((p * (i + 1 ) ) = (factorial ((i + 1 )))) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) (sublist (0) ((i + 1 )) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
) \/
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  TT && emp 
|--
  “ ((p * (i + 1 ) ) = (factorial ((i + 1 )))) ” 
  &&  “ ((s + (i + 1 ) ) = (triangular ((i + 1 )))) ” 
  &&  “ ((app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((s + (i + 1 ) )) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((f_seq (n0))))) ”
  &&  emp
).

Definition p106_f_entail_wit_2_2_split_goal_1 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((p * (i + 1 ) ) = (factorial ((i + 1 ))))
.

Definition p106_f_entail_wit_2_2_split_goal_2 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((s + (i + 1 ) ) = (triangular ((i + 1 ))))
.

Definition p106_f_entail_wit_2_2_split_goal_3 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((app ((sublist (0) (i) ((f_seq (n0))))) ((cons ((s + (i + 1 ) )) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((f_seq (n0)))))
.

Definition p106_f_return_wit_1 := 
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data_2 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data_2 i n0 )
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = n0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (f_seq (n0))) ” 
  &&  “ (problem_106_spec n0 output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data output_size output_l )
) \/
(
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  TT && emp 
|--
  “ (problem_106_spec n0 (f_seq (n0)) ) ” 
  &&  “ ((sublist (0) (i) ((f_seq (n0)))) = (f_seq (n0))) ”
  &&  emp
).

Definition p106_f_return_wit_1_split_goal_1 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  (problem_106_spec n0 (f_seq (n0)) )
.

Definition p106_f_return_wit_1_split_goal_2 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_106_pre n0 )) (PreH9 : (f_seq_int_range n0 )) (PreH10 : ((Zlength ((f_seq (n0)))) = n0)) (PreH11 : (s = (triangular (i)))) (PreH12 : (p = (factorial (i)))) ,
  ((sublist (0) (i) ((f_seq (n0)))) = (f_seq (n0)))
.

Definition p106_f_partial_solve_wit_1 := 
forall (n_pre: Z) (n0: Z) (PreH1 : (n_pre = n0)) (PreH2 : (1 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (problem_106_pre n0 )) (PreH5 : (f_seq_int_range n0 )) ,
  TT && emp 
|--
  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  emp
.

Definition p106_f_partial_solve_wit_2_pure := 
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (1 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_106_pre n0 )) (PreH6 : (f_seq_int_range n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p106_f_partial_solve_wit_2_aux := 
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (1 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_106_pre n0 )) (PreH6 : (f_seq_int_range n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
.

Definition p106_f_partial_solve_wit_2 := p106_f_partial_solve_wit_2_pure -> p106_f_partial_solve_wit_2_aux.

Definition p106_f_partial_solve_wit_3 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) = 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (((i + 1 ) % ( 2 ) ) = 0) ” 
  &&  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ ((Zlength ((f_seq (n0)))) = n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
.

Definition p106_f_partial_solve_wit_4 := 
forall (n0: Z) (p: Z) (s: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((i + 1 ) % ( 2 ) ) <> 0)) (PreH2 : (i < n0)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (1 <= n0)) (PreH6 : (n0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n0)) (PreH9 : (problem_106_pre n0 )) (PreH10 : (f_seq_int_range n0 )) (PreH11 : ((Zlength ((f_seq (n0)))) = n0)) (PreH12 : (s = (triangular (i)))) (PreH13 : (p = (factorial (i)))) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (((i + 1 ) % ( 2 ) ) <> 0) ” 
  &&  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (problem_106_pre n0 ) ” 
  &&  “ (f_seq_int_range n0 ) ” 
  &&  “ ((Zlength ((f_seq (n0)))) = n0) ” 
  &&  “ (s = (triangular (i))) ” 
  &&  “ (p = (factorial (i))) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((f_seq (n0)))) )
.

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
Axiom proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Axiom proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Axiom proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Axiom proof_of_p106_f_partial_solve_wit_1 : p106_f_partial_solve_wit_1.
Axiom proof_of_p106_f_partial_solve_wit_2_pure : p106_f_partial_solve_wit_2_pure.
Axiom proof_of_p106_f_partial_solve_wit_2 : p106_f_partial_solve_wit_2.
Axiom proof_of_p106_f_partial_solve_wit_3 : p106_f_partial_solve_wit_3.
Axiom proof_of_p106_f_partial_solve_wit_4 : p106_f_partial_solve_wit_4.

End VC_Correct.
