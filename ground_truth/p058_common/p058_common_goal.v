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
Require Import p058_common.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function contains -----*)

Definition contains_safety_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (n_pre = (Zlength (l)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition contains_safety_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth (i - 0 ) l 0) = x_pre)) (PreH2 : (i < n_pre)) (PreH3 : (n_pre = (Zlength (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (IntArray.seg a_pre 0 n_pre l )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition contains_safety_wit_3 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth (i - 0 ) l 0) <> x_pre)) (PreH2 : (i < n_pre)) (PreH3 : (n_pre = (Zlength (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (IntArray.seg a_pre 0 n_pre l )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition contains_safety_wit_4 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (n_pre = (Zlength (l)))) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition contains_entail_wit_1 := 
(
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (n_pre = (Zlength (l)))) ,
  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (l) (0)) <> x_pre)) ”
  &&  (IntArray.seg a_pre 0 n_pre l )
) \/
(
forall (x_pre: Z) (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (n_pre = (Zlength (l)))) ,
  TT && emp 
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (l) (0)) <> x_pre)) ”
  &&  emp
).

Definition contains_entail_wit_1_split_goal_1 := 
forall (x_pre: Z) (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (n_pre = (Zlength (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (l) (0)) <> x_pre))
.

Definition contains_entail_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth (i - 0 ) l 0) <> x_pre)) (PreH2 : (i < n_pre)) (PreH3 : (n_pre = (Zlength (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (l) (0)) <> x_pre)) ”
  &&  (IntArray.seg a_pre 0 n_pre l )
.

Definition contains_return_wit_1 := 
(
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (n_pre = (Zlength (l)))) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (0 = 0) ” 
  &&  “ (list_not_contains x_pre l ) ” 
  &&  “ (n_pre = (Zlength (l))) ”
  &&  (IntArray.seg a_pre 0 n_pre l )
) \/
(
forall (x_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (n_pre = (Zlength (l)))) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  TT && emp 
|--
  “ (list_not_contains x_pre l ) ”
  &&  emp
).

Definition contains_return_wit_1_split_goal_1 := 
forall (x_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (n_pre = (Zlength (l)))) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (list_not_contains x_pre l )
.

Definition contains_return_wit_2 := 
(
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth (i - 0 ) l 0) = x_pre)) (PreH2 : (i < n_pre)) (PreH3 : (n_pre = (Zlength (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (1 <> 0) ” 
  &&  “ (list_contains x_pre l ) ” 
  &&  “ (n_pre = (Zlength (l))) ”
  &&  (IntArray.seg a_pre 0 n_pre l )
) \/
(
forall (x_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth (i - 0 ) l 0) = x_pre)) (PreH2 : (i < n_pre)) (PreH3 : (n_pre = (Zlength (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  TT && emp 
|--
  “ (list_contains x_pre l ) ”
  &&  emp
).

Definition contains_return_wit_2_split_goal_1 := 
forall (x_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth (i - 0 ) l 0) = x_pre)) (PreH2 : (i < n_pre)) (PreH3 : (n_pre = (Zlength (l)))) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (list_contains x_pre l )
.

Definition contains_partial_solve_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (n_pre = (Zlength (l)))) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre))) ,
  (IntArray.seg a_pre 0 n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (n_pre = (Zlength (l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (l) (0)) <> x_pre)) ”
  &&  (((a_pre + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) l 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l )
.

(*----- Function p058_common -----*)

Definition p058_common_safety_wit_1 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l1_size_pre)) (PreH3 : (l1_size_pre < INT_MAX)) (PreH4 : (0 <= l2_size_pre)) (PreH5 : (l2_size_pre < INT_MAX)) (PreH6 : (l1_size_pre = (Zlength (input_l1)))) (PreH7 : (l2_size_pre = (Zlength (input_l2)))) (PreH8 : (problem_58_pre input_l1 input_l2 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p058_common_safety_wit_2 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l1_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p058_common_safety_wit_3 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l1_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p058_common_safety_wit_4 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l1 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ False ”
.

Definition p058_common_safety_wit_5 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ False ”
.

Definition p058_common_safety_wit_6 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 = 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  ((( &( "in_l2" ) )) # Int  |-> retval_2)
  **  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ False ”
.

Definition p058_common_safety_wit_7 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  ((( &( "in_l2" ) )) # Int  |-> retval_2)
  **  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ False ”
.

Definition p058_common_safety_wit_8 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l1_size_pre )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  ((( &( "in_l2" ) )) # Int  |-> retval_2)
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p058_common_safety_wit_9 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l1_size_pre )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  ((( &( "in_l2" ) )) # Int  |-> retval_2)
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p058_common_safety_wit_10 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l1_size_pre )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p058_common_safety_wit_11 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 = 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p058_common_safety_wit_12 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l1 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p058_common_safety_wit_13 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= l1_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l1_size_pre)) (PreH5 : (l1_size_pre < INT_MAX)) (PreH6 : (0 <= l2_size_pre)) (PreH7 : (l2_size_pre < INT_MAX)) (PreH8 : (l1_size_pre = (Zlength (input_l1)))) (PreH9 : (l2_size_pre = (Zlength (input_l2)))) (PreH10 : (problem_58_pre input_l1 input_l2 )) (PreH11 : (0 <= i)) (PreH12 : (i <= l1_size_pre)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (common_first_loop input_l1 input_l2 i output_l )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p058_common_entail_wit_1 := 
(
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  (IntArray.undef_full retval_2 l1_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 0 output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 l1_size_pre )
) \/
(
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (common_first_loop input_l1 input_l2 0 (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
).

Definition p058_common_entail_wit_1_split_goal_1 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (common_first_loop input_l1 input_l2 0 (@nil Z) ) ”
.

Definition p058_common_entail_wit_1_split_goal_2 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (0 = (Zlength ((@nil Z)))) ”
.

Definition p058_common_entail_wit_1_split_goal_spatial := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l1_size_pre)) (PreH4 : (l1_size_pre < INT_MAX)) (PreH5 : (0 <= l2_size_pre)) (PreH6 : (l2_size_pre < INT_MAX)) (PreH7 : (l1_size_pre = (Zlength (input_l1)))) (PreH8 : (l2_size_pre = (Zlength (input_l2)))) (PreH9 : (problem_58_pre input_l1 input_l2 )) ,
  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
.

Definition p058_common_entail_wit_2_1 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 = 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (retval_2 = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) input_l2 ) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ” 
  &&  “ (retval_2 = 0) ”
  &&  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_entail_wit_2_2 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 = 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (retval_2 = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) input_l2 ) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ” 
  &&  “ (retval_2 = 0) ”
  &&  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_entail_wit_3_1 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (retval_2 <> 0) ” 
  &&  “ (list_contains (Znth i input_l1 0) input_l2 ) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ” 
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_entail_wit_3_2 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (retval_2 <> 0) ” 
  &&  “ (list_contains (Znth i input_l1 0) input_l2 ) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ” 
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_entail_wit_4_1 := 
(
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons ((Znth i input_l1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l1_size_pre )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l1_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) l1_size_pre )
) \/
(
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 <> 0)) ,
  TT && emp 
|--
  “ (common_first_loop input_l1 input_l2 (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l1 0)) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l1 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition p058_common_entail_wit_4_1_split_goal_1 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 <> 0)) ,
  (common_first_loop input_l1 input_l2 (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l1 0)) ((@nil Z))))) )
.

Definition p058_common_entail_wit_4_1_split_goal_2 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 <> 0)) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l1 0)) ((@nil Z))))))))
.

Definition p058_common_entail_wit_4_2 := 
(
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 = 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
) \/
(
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 = 0)) ,
  TT && emp 
|--
  “ (common_first_loop input_l1 input_l2 (i + 1 ) output_l_2 ) ”
  &&  emp
).

Definition p058_common_entail_wit_4_2_split_goal_1 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (list_not_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l_2 )) (PreH7 : (output_size = (Zlength (output_l_2)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l_2)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l_2 )) (PreH24 : (retval_2 = 0)) ,
  (common_first_loop input_l1 input_l2 (i + 1 ) output_l_2 )
.

Definition p058_common_entail_wit_4_3 := 
(
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l1 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l_2)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
) \/
(
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l1 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l_2)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  TT && emp 
|--
  “ (common_first_loop input_l1 input_l2 (i + 1 ) output_l_2 ) ”
  &&  emp
).

Definition p058_common_entail_wit_4_3_split_goal_1 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l1 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l_2)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (common_first_loop input_l1 input_l2 (i + 1 ) output_l_2 )
.

Definition p058_common_return_wit_1 := 
(
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (IntArray.full data_2 l1_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
|--
  EX (data_l: (@list Z))  (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l1_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (l1_size_pre = (Zlength (data_l))) ” 
  &&  “ ((sublist (0) (output_size) (data_l)) = output_l) ” 
  &&  “ (problem_58_spec input_l1 input_l2 output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
  **  (IntArray.full data l1_size_pre data_l )
) \/
(
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  TT && emp 
|--
  “ (problem_58_spec input_l1 input_l2 (sublist (0) ((Zlength (output_l))) (sorted_full_l)) ) ” 
  &&  “ ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) (sorted_full_l)) = (sublist (0) ((Zlength (output_l))) (sorted_full_l))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))) <= l1_size_pre) ” 
  &&  “ (0 <= (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ”
  &&  emp
).

Definition p058_common_return_wit_1_split_goal_1 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (problem_58_spec input_l1 input_l2 (sublist (0) ((Zlength (output_l))) (sorted_full_l)) )
.

Definition p058_common_return_wit_1_split_goal_2 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) (sorted_full_l)) = (sublist (0) ((Zlength (output_l))) (sorted_full_l)))
.

Definition p058_common_return_wit_1_split_goal_3 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))) <= l1_size_pre)
.

Definition p058_common_return_wit_1_split_goal_4 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (0 <= (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p058_common_return_wit_1_split_goal_5 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p058_common_return_wit_1_split_goal_6 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p058_common_return_wit_1_split_goal_7 := 
forall (l2_size_pre: Z) (l1_size_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l1_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l1_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l1_size_pre)) (PreH10 : (l1_size_pre < INT_MAX)) (PreH11 : (0 <= l2_size_pre)) (PreH12 : (l2_size_pre < INT_MAX)) (PreH13 : (l1_size_pre = (Zlength (input_l1)))) (PreH14 : (l2_size_pre = (Zlength (input_l2)))) (PreH15 : (problem_58_pre input_l1 input_l2 )) (PreH16 : (0 <= i)) (PreH17 : (i <= l1_size_pre)) (PreH18 : (0 <= output_size_2)) (PreH19 : (output_size_2 <= i)) (PreH20 : (output_size_2 = (Zlength (output_l_2)))) (PreH21 : (common_first_loop input_l1 input_l2 i output_l_2 )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p058_common_partial_solve_wit_1 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (PreH1 : (0 <= l1_size_pre)) (PreH2 : (l1_size_pre < INT_MAX)) (PreH3 : (0 <= l2_size_pre)) (PreH4 : (l2_size_pre < INT_MAX)) (PreH5 : (l1_size_pre = (Zlength (input_l1)))) (PreH6 : (l2_size_pre = (Zlength (input_l2)))) (PreH7 : (problem_58_pre input_l1 input_l2 )) ,
  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ”
  &&  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
.

Definition p058_common_partial_solve_wit_2_pure := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l1_size_pre)) (PreH3 : (l1_size_pre < INT_MAX)) (PreH4 : (0 <= l2_size_pre)) (PreH5 : (l2_size_pre < INT_MAX)) (PreH6 : (l1_size_pre = (Zlength (input_l1)))) (PreH7 : (l2_size_pre = (Zlength (input_l2)))) (PreH8 : (problem_58_pre input_l1 input_l2 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (l1_size_pre >= 0) ” 
  &&  “ (l1_size_pre < INT_MAX) ”
.

Definition p058_common_partial_solve_wit_2_aux := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l1_size_pre)) (PreH3 : (l1_size_pre < INT_MAX)) (PreH4 : (0 <= l2_size_pre)) (PreH5 : (l2_size_pre < INT_MAX)) (PreH6 : (l1_size_pre = (Zlength (input_l1)))) (PreH7 : (l2_size_pre = (Zlength (input_l2)))) (PreH8 : (problem_58_pre input_l1 input_l2 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
|--
  “ (l1_size_pre >= 0) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.full l2_pre l2_size_pre input_l2 )
.

Definition p058_common_partial_solve_wit_2 := p058_common_partial_solve_wit_2_pure -> p058_common_partial_solve_wit_2_aux.

Definition p058_common_partial_solve_wit_3 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < l1_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l1_size_pre)) (PreH5 : (l1_size_pre < INT_MAX)) (PreH6 : (0 <= l2_size_pre)) (PreH7 : (l2_size_pre < INT_MAX)) (PreH8 : (l1_size_pre = (Zlength (input_l1)))) (PreH9 : (l2_size_pre = (Zlength (input_l2)))) (PreH10 : (problem_58_pre input_l1 input_l2 )) (PreH11 : (0 <= i)) (PreH12 : (i <= l1_size_pre)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (common_first_loop input_l1 input_l2 i output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ”
  &&  (((l1_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l1 0))
  **  (IntArray.missing_i l1_pre i 0 l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_partial_solve_wit_4_pure := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < l1_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l1_size_pre)) (PreH5 : (l1_size_pre < INT_MAX)) (PreH6 : (0 <= l2_size_pre)) (PreH7 : (l2_size_pre < INT_MAX)) (PreH8 : (l1_size_pre = (Zlength (input_l1)))) (PreH9 : (l2_size_pre = (Zlength (input_l2)))) (PreH10 : (problem_58_pre input_l1 input_l2 )) (PreH11 : (0 <= i)) (PreH12 : (i <= l1_size_pre)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (common_first_loop input_l1 input_l2 i output_l )) ,
  ((( &( "in_output" ) )) # Int  |->_)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
.

Definition p058_common_partial_solve_wit_4_aux := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < l1_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l1_size_pre)) (PreH5 : (l1_size_pre < INT_MAX)) (PreH6 : (0 <= l2_size_pre)) (PreH7 : (l2_size_pre < INT_MAX)) (PreH8 : (l1_size_pre = (Zlength (input_l1)))) (PreH9 : (l2_size_pre = (Zlength (input_l2)))) (PreH10 : (problem_58_pre input_l1 input_l2 )) (PreH11 : (0 <= i)) (PreH12 : (i <= l1_size_pre)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (common_first_loop input_l1 input_l2 i output_l )) ,
  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_partial_solve_wit_4 := p058_common_partial_solve_wit_4_pure -> p058_common_partial_solve_wit_4_aux.

Definition p058_common_partial_solve_wit_5_pure := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l )) ,
  ((( &( "in_l2" ) )) # Int  |->_)
  **  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l1 0))
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ”
.

Definition p058_common_partial_solve_wit_5_aux := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l1_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l1_size_pre)) (PreH9 : (l1_size_pre < INT_MAX)) (PreH10 : (0 <= l2_size_pre)) (PreH11 : (l2_size_pre < INT_MAX)) (PreH12 : (l1_size_pre = (Zlength (input_l1)))) (PreH13 : (l2_size_pre = (Zlength (input_l2)))) (PreH14 : (problem_58_pre input_l1 input_l2 )) (PreH15 : (0 <= i)) (PreH16 : (i <= l1_size_pre)) (PreH17 : (0 <= output_size)) (PreH18 : (output_size <= i)) (PreH19 : (output_size = (Zlength (output_l)))) (PreH20 : (common_first_loop input_l1 input_l2 i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ”
  &&  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
.

Definition p058_common_partial_solve_wit_5 := p058_common_partial_solve_wit_5_pure -> p058_common_partial_solve_wit_5_aux.

Definition p058_common_partial_solve_wit_6 := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (list_contains (Znth i input_l1 0) input_l2 )) (PreH3 : (l2_size_pre = (Zlength (input_l2)))) (PreH4 : (retval = 0)) (PreH5 : (retval = 0)) (PreH6 : (list_not_contains (Znth i input_l1 0) output_l )) (PreH7 : (output_size = (Zlength (output_l)))) (PreH8 : (i < l1_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= l1_size_pre)) (PreH12 : (l1_size_pre < INT_MAX)) (PreH13 : (0 <= l2_size_pre)) (PreH14 : (l2_size_pre < INT_MAX)) (PreH15 : (l1_size_pre = (Zlength (input_l1)))) (PreH16 : (l2_size_pre = (Zlength (input_l2)))) (PreH17 : (problem_58_pre input_l1 input_l2 )) (PreH18 : (0 <= i)) (PreH19 : (i <= l1_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (common_first_loop input_l1 input_l2 i output_l )) (PreH24 : (retval_2 <> 0)) ,
  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (retval_2 <> 0) ” 
  &&  “ (list_contains (Znth i input_l1 0) input_l2 ) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l1 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ” 
  &&  “ (retval_2 <> 0) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) l1_size_pre )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p058_common_partial_solve_wit_7_pure := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= l1_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l1_size_pre)) (PreH5 : (l1_size_pre < INT_MAX)) (PreH6 : (0 <= l2_size_pre)) (PreH7 : (l2_size_pre < INT_MAX)) (PreH8 : (l1_size_pre = (Zlength (input_l1)))) (PreH9 : (l2_size_pre = (Zlength (input_l2)))) (PreH10 : (problem_58_pre input_l1 input_l2 )) (PreH11 : (0 <= i)) (PreH12 : (i <= l1_size_pre)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (common_first_loop input_l1 input_l2 i output_l )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l1_size" ) )) # Int  |-> l1_size_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "l2_size" ) )) # Int  |-> l2_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l1_size_pre) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ”
.

Definition p058_common_partial_solve_wit_7_aux := 
forall (l2_size_pre: Z) (l2_pre: Z) (l1_size_pre: Z) (l1_pre: Z) (input_l2: (@list Z)) (input_l1: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= l1_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l1_size_pre)) (PreH5 : (l1_size_pre < INT_MAX)) (PreH6 : (0 <= l2_size_pre)) (PreH7 : (l2_size_pre < INT_MAX)) (PreH8 : (l1_size_pre = (Zlength (input_l1)))) (PreH9 : (l2_size_pre = (Zlength (input_l2)))) (PreH10 : (problem_58_pre input_l1 input_l2 )) (PreH11 : (0 <= i)) (PreH12 : (i <= l1_size_pre)) (PreH13 : (0 <= output_size)) (PreH14 : (output_size <= i)) (PreH15 : (output_size = (Zlength (output_l)))) (PreH16 : (common_first_loop input_l1 input_l2 i output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l1_size_pre) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (i >= l1_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l1_size_pre) ” 
  &&  “ (l1_size_pre < INT_MAX) ” 
  &&  “ (0 <= l2_size_pre) ” 
  &&  “ (l2_size_pre < INT_MAX) ” 
  &&  “ (l1_size_pre = (Zlength (input_l1))) ” 
  &&  “ (l2_size_pre = (Zlength (input_l2))) ” 
  &&  “ (problem_58_pre input_l1 input_l2 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l1_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (common_first_loop input_l1 input_l2 i output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l1_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l1_pre l1_size_pre input_l1 )
  **  (IntArray.seg l2_pre 0 l2_size_pre input_l2 )
.

Definition p058_common_partial_solve_wit_7 := p058_common_partial_solve_wit_7_pure -> p058_common_partial_solve_wit_7_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_contains_safety_wit_1 : contains_safety_wit_1.
Axiom proof_of_contains_safety_wit_2 : contains_safety_wit_2.
Axiom proof_of_contains_safety_wit_3 : contains_safety_wit_3.
Axiom proof_of_contains_safety_wit_4 : contains_safety_wit_4.
Axiom proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Axiom proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Axiom proof_of_contains_return_wit_1 : contains_return_wit_1.
Axiom proof_of_contains_return_wit_2 : contains_return_wit_2.
Axiom proof_of_contains_partial_solve_wit_1 : contains_partial_solve_wit_1.
Axiom proof_of_p058_common_safety_wit_1 : p058_common_safety_wit_1.
Axiom proof_of_p058_common_safety_wit_2 : p058_common_safety_wit_2.
Axiom proof_of_p058_common_safety_wit_3 : p058_common_safety_wit_3.
Axiom proof_of_p058_common_safety_wit_4 : p058_common_safety_wit_4.
Axiom proof_of_p058_common_safety_wit_5 : p058_common_safety_wit_5.
Axiom proof_of_p058_common_safety_wit_6 : p058_common_safety_wit_6.
Axiom proof_of_p058_common_safety_wit_7 : p058_common_safety_wit_7.
Axiom proof_of_p058_common_safety_wit_8 : p058_common_safety_wit_8.
Axiom proof_of_p058_common_safety_wit_9 : p058_common_safety_wit_9.
Axiom proof_of_p058_common_safety_wit_10 : p058_common_safety_wit_10.
Axiom proof_of_p058_common_safety_wit_11 : p058_common_safety_wit_11.
Axiom proof_of_p058_common_safety_wit_12 : p058_common_safety_wit_12.
Axiom proof_of_p058_common_safety_wit_13 : p058_common_safety_wit_13.
Axiom proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Axiom proof_of_p058_common_entail_wit_2_1 : p058_common_entail_wit_2_1.
Axiom proof_of_p058_common_entail_wit_2_2 : p058_common_entail_wit_2_2.
Axiom proof_of_p058_common_entail_wit_3_1 : p058_common_entail_wit_3_1.
Axiom proof_of_p058_common_entail_wit_3_2 : p058_common_entail_wit_3_2.
Axiom proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Axiom proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Axiom proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Axiom proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Axiom proof_of_p058_common_partial_solve_wit_1 : p058_common_partial_solve_wit_1.
Axiom proof_of_p058_common_partial_solve_wit_2_pure : p058_common_partial_solve_wit_2_pure.
Axiom proof_of_p058_common_partial_solve_wit_2 : p058_common_partial_solve_wit_2.
Axiom proof_of_p058_common_partial_solve_wit_3 : p058_common_partial_solve_wit_3.
Axiom proof_of_p058_common_partial_solve_wit_4_pure : p058_common_partial_solve_wit_4_pure.
Axiom proof_of_p058_common_partial_solve_wit_4 : p058_common_partial_solve_wit_4.
Axiom proof_of_p058_common_partial_solve_wit_5_pure : p058_common_partial_solve_wit_5_pure.
Axiom proof_of_p058_common_partial_solve_wit_5 : p058_common_partial_solve_wit_5.
Axiom proof_of_p058_common_partial_solve_wit_6 : p058_common_partial_solve_wit_6.
Axiom proof_of_p058_common_partial_solve_wit_7_pure : p058_common_partial_solve_wit_7_pure.
Axiom proof_of_p058_common_partial_solve_wit_7 : p058_common_partial_solve_wit_7.

End VC_Correct.
