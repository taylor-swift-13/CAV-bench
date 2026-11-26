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
Require Import p100_make_a_pile.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p100_make_a_pile -----*)

Definition p100_make_a_pile_safety_wit_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_100_pre n0 )) (PreH7 : (pile_int_range n0 )) ,
  ((( &( "i" ) )) # Int  |->_)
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

Definition p100_make_a_pile_safety_wit_2 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) ((make_pile (n0))))) ((cons ((n0 + (2 * i ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p100_make_a_pile_safety_wit_3 := 
(
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((n0 + (2 * i ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n0 + (2 * i ) )) ”
) \/
(
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((n0 + (2 * i ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n0 + (2 * i ) )) ”
).

Definition p100_make_a_pile_safety_wit_3_split_goal_1 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((n0 + (2 * i ) ) <= INT_MAX) ”
.

Definition p100_make_a_pile_safety_wit_3_split_goal_2 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((INT_MIN) <= (n0 + (2 * i ) )) ”
.

Definition p100_make_a_pile_safety_wit_4 := 
(
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((2 * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (2 * i )) ”
) \/
(
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((2 * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (2 * i )) ”
).

Definition p100_make_a_pile_safety_wit_4_split_goal_1 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((2 * i ) <= INT_MAX) ”
.

Definition p100_make_a_pile_safety_wit_4_split_goal_2 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ ((INT_MIN) <= (2 * i )) ”
.

Definition p100_make_a_pile_safety_wit_5 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p100_make_a_pile_entail_wit_1 := 
(
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_100_pre n0 )) (PreH7 : (pile_int_range n0 )) ,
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
  &&  “ (problem_100_pre n0 ) ” 
  &&  “ (pile_int_range n0 ) ” 
  &&  “ ((Zlength ((make_pile (n0)))) = n0) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg retval_2 0 0 (sublist (0) (0) ((make_pile (n0)))) )
  **  (IntArray.undef_seg retval_2 0 n0 )
) \/
(
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_100_pre n0 )) (PreH7 : (pile_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ ((Zlength ((make_pile (n_pre)))) = n_pre) ” 
  &&  “ ((sublist (0) (0) ((make_pile (n_pre)))) = (@nil Z)) ”
  &&  (IntArray.undef_seg retval_2 0 n0 )
).

Definition p100_make_a_pile_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_100_pre n0 )) (PreH7 : (pile_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ ((Zlength ((make_pile (n_pre)))) = n_pre) ”
.

Definition p100_make_a_pile_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_100_pre n0 )) (PreH7 : (pile_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  “ ((sublist (0) (0) ((make_pile (n_pre)))) = (@nil Z)) ”
.

Definition p100_make_a_pile_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_100_pre n0 )) (PreH7 : (pile_int_range n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  (IntArray.undef_seg retval_2 0 n0 )
.

Definition p100_make_a_pile_entail_wit_2 := 
(
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  (IntArray.seg data 0 (i + 1 ) (app ((sublist (0) (i) ((make_pile (n0))))) ((cons ((n0 + (2 * i ) )) ((@nil Z))))) )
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
  &&  “ (problem_100_pre n0 ) ” 
  &&  “ (pile_int_range n0 ) ” 
  &&  “ ((Zlength ((make_pile (n0)))) = n0) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 (i + 1 ) (sublist (0) ((i + 1 )) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data (i + 1 ) n0 )
) \/
(
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) ((make_pile (n0))))) ((cons ((n0 + (2 * i ) )) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((make_pile (n0))))) ”
  &&  emp
).

Definition p100_make_a_pile_entail_wit_2_split_goal_1 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((app ((sublist (0) (i) ((make_pile (n0))))) ((cons ((n0 + (2 * i ) )) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((make_pile (n0)))))
.

Definition p100_make_a_pile_return_wit_1 := 
(
forall (n0: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data_2 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data_2 i n0 )
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = n0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_l = (make_pile (n0))) ” 
  &&  “ (problem_100_spec n0 output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data output_size output_l )
) \/
(
forall (n0: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  TT && emp 
|--
  “ (problem_100_spec n0 (make_pile (n0)) ) ” 
  &&  “ ((sublist (0) (i) ((make_pile (n0)))) = (make_pile (n0))) ”
  &&  emp
).

Definition p100_make_a_pile_return_wit_1_split_goal_1 := 
forall (n0: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  (problem_100_spec n0 (make_pile (n0)) )
.

Definition p100_make_a_pile_return_wit_1_split_goal_2 := 
forall (n0: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n0)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((sublist (0) (i) ((make_pile (n0)))) = (make_pile (n0)))
.

Definition p100_make_a_pile_partial_solve_wit_1 := 
forall (n_pre: Z) (n0: Z) (PreH1 : (n_pre = n0)) (PreH2 : (1 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (problem_100_pre n0 )) (PreH5 : (pile_int_range n0 )) ,
  TT && emp 
|--
  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_100_pre n0 ) ” 
  &&  “ (pile_int_range n0 ) ”
  &&  emp
.

Definition p100_make_a_pile_partial_solve_wit_2_pure := 
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (1 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_100_pre n0 )) (PreH6 : (pile_int_range n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p100_make_a_pile_partial_solve_wit_2_aux := 
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (1 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_100_pre n0 )) (PreH6 : (pile_int_range n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_100_pre n0 ) ” 
  &&  “ (pile_int_range n0 ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n_pre)
.

Definition p100_make_a_pile_partial_solve_wit_2 := p100_make_a_pile_partial_solve_wit_2_pure -> p100_make_a_pile_partial_solve_wit_2_aux.

Definition p100_make_a_pile_partial_solve_wit_3 := 
forall (n0: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < n0)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (1 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n0)) (PreH8 : (problem_100_pre n0 )) (PreH9 : (pile_int_range n0 )) (PreH10 : ((Zlength ((make_pile (n0)))) = n0)) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
  **  (IntArray.undef_seg data i n0 )
|--
  “ (i < n0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (1 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (problem_100_pre n0 ) ” 
  &&  “ (pile_int_range n0 ) ” 
  &&  “ ((Zlength ((make_pile (n0)))) = n0) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n0)
  **  (IntArray.seg data 0 i (sublist (0) (i) ((make_pile (n0)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p100_make_a_pile_safety_wit_1 : p100_make_a_pile_safety_wit_1.
Axiom proof_of_p100_make_a_pile_safety_wit_2 : p100_make_a_pile_safety_wit_2.
Axiom proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Axiom proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Axiom proof_of_p100_make_a_pile_safety_wit_5 : p100_make_a_pile_safety_wit_5.
Axiom proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Axiom proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Axiom proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_1 : p100_make_a_pile_partial_solve_wit_1.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_2_pure : p100_make_a_pile_partial_solve_wit_2_pure.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_2 : p100_make_a_pile_partial_solve_wit_2.
Axiom proof_of_p100_make_a_pile_partial_solve_wit_3 : p100_make_a_pile_partial_solve_wit_3.

End VC_Correct.
