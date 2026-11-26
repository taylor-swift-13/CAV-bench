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
Require Import p034_unique.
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

(*----- Function p034_unique -----*)

Definition p034_unique_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (l_size_pre = (Zlength (input_l)))) (PreH5 : (problem_34_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p034_unique_safety_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (l_size_pre = (Zlength (input_l)))) (PreH6 : (problem_34_pre input_l )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p034_unique_safety_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (l_size_pre = (Zlength (input_l)))) (PreH6 : (problem_34_pre input_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p034_unique_safety_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ False ”
.

Definition p034_unique_safety_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ False ”
.

Definition p034_unique_safety_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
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

Definition p034_unique_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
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

Definition p034_unique_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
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

Definition p034_unique_safety_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p034_unique_safety_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= l_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (l_size_pre = (Zlength (input_l)))) (PreH7 : (problem_34_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= l_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_first_loop input_l i output_l )) ,
  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p034_unique_entail_wit_1 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (l_size_pre = (Zlength (input_l)))) (PreH6 : (problem_34_pre input_l )) ,
  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l 0 output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 l_size_pre )
) \/
(
forall (l_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (l_size_pre = (Zlength (input_l)))) (PreH6 : (problem_34_pre input_l )) ,
  TT && emp 
|--
  “ (unique_first_loop input_l 0 (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p034_unique_entail_wit_1_split_goal_1 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (l_size_pre = (Zlength (input_l)))) (PreH6 : (problem_34_pre input_l )) ,
  (unique_first_loop input_l 0 (@nil Z) )
.

Definition p034_unique_entail_wit_1_split_goal_2 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (l_size_pre = (Zlength (input_l)))) (PreH6 : (problem_34_pre input_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p034_unique_entail_wit_2_1 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
) \/
(
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  TT && emp 
|--
  “ (unique_first_loop input_l (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition p034_unique_entail_wit_2_1_split_goal_1 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  (unique_first_loop input_l (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
.

Definition p034_unique_entail_wit_2_1_split_goal_2 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))))))
.

Definition p034_unique_entail_wit_2_2 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l (i + 1 ) output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
) \/
(
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  TT && emp 
|--
  “ (unique_first_loop input_l (i + 1 ) output_l_2 ) ”
  &&  emp
).

Definition p034_unique_entail_wit_2_2_split_goal_1 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (list_contains (Znth i input_l 0) output_l_2 )) (PreH4 : (output_size = (Zlength (output_l_2)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l_2)))) (PreH17 : (unique_first_loop input_l i output_l_2 )) ,
  (unique_first_loop input_l (i + 1 ) output_l_2 )
.

Definition p034_unique_return_wit_1 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  (IntArray.full data_2 l_size_pre sorted_full_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  EX (data_l: (@list Z))  (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (l_size_pre = (Zlength (data_l))) ” 
  &&  “ ((sublist (0) (output_size) (data_l)) = output_l) ” 
  &&  “ (problem_34_spec input_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.full data l_size_pre data_l )
) \/
(
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  TT && emp 
|--
  “ (problem_34_spec input_l (sublist (0) ((Zlength (output_l))) (sorted_full_l)) ) ” 
  &&  “ ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) (sorted_full_l)) = (sublist (0) ((Zlength (output_l))) (sorted_full_l))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))) <= l_size_pre) ” 
  &&  “ (0 <= (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) ”
  &&  emp
).

Definition p034_unique_return_wit_1_split_goal_1 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  (problem_34_spec input_l (sublist (0) ((Zlength (output_l))) (sorted_full_l)) )
.

Definition p034_unique_return_wit_1_split_goal_2 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l))))) (sorted_full_l)) = (sublist (0) ((Zlength (output_l))) (sorted_full_l)))
.

Definition p034_unique_return_wit_1_split_goal_3 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  ((Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))) <= l_size_pre)
.

Definition p034_unique_return_wit_1_split_goal_4 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  (0 <= (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p034_unique_return_wit_1_split_goal_5 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p034_unique_return_wit_1_split_goal_6 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p034_unique_return_wit_1_split_goal_7 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (output_size_2: Z) (i: Z) (data_2: Z) (out: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (output_size_2 = (Zlength (sorted_l)))) (PreH2 : (l_size_pre = (Zlength (sorted_full_l)))) (PreH3 : ((sublist (0) (output_size_2) (sorted_full_l)) = sorted_l)) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : (Permutation output_l_2 sorted_l )) (PreH6 : (i >= l_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (data_2 <> 0)) (PreH9 : (0 <= l_size_pre)) (PreH10 : (l_size_pre < INT_MAX)) (PreH11 : (l_size_pre = (Zlength (input_l)))) (PreH12 : (problem_34_pre input_l )) (PreH13 : (0 <= i)) (PreH14 : (i <= l_size_pre)) (PreH15 : (0 <= output_size_2)) (PreH16 : (output_size_2 <= i)) (PreH17 : (output_size_2 = (Zlength (output_l_2)))) (PreH18 : (unique_first_loop input_l i output_l_2 )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (sorted_full_l)))))
.

Definition p034_unique_partial_solve_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= l_size_pre)) (PreH2 : (l_size_pre < INT_MAX)) (PreH3 : (l_size_pre = (Zlength (input_l)))) (PreH4 : (problem_34_pre input_l )) ,
  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
.

Definition p034_unique_partial_solve_wit_2_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (l_size_pre = (Zlength (input_l)))) (PreH5 : (problem_34_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p034_unique_partial_solve_wit_2_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (l_size_pre = (Zlength (input_l)))) (PreH5 : (problem_34_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p034_unique_partial_solve_wit_2 := p034_unique_partial_solve_wit_2_pure -> p034_unique_partial_solve_wit_2_aux.

Definition p034_unique_partial_solve_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (l_size_pre = (Zlength (input_l)))) (PreH7 : (problem_34_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= l_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_first_loop input_l i output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l i output_l ) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition p034_unique_partial_solve_wit_4_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (l_size_pre = (Zlength (input_l)))) (PreH7 : (problem_34_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= l_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_first_loop input_l i output_l )) ,
  ((( &( "in_output" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ”
.

Definition p034_unique_partial_solve_wit_4_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (l_size_pre = (Zlength (input_l)))) (PreH7 : (problem_34_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= l_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_first_loop input_l i output_l )) ,
  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size < INT_MAX) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l i output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition p034_unique_partial_solve_wit_4 := p034_unique_partial_solve_wit_4_pure -> p034_unique_partial_solve_wit_4_aux.

Definition p034_unique_partial_solve_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (list_not_contains (Znth i input_l 0) output_l )) (PreH4 : (output_size = (Zlength (output_l)))) (PreH5 : (i < l_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= l_size_pre)) (PreH9 : (l_size_pre < INT_MAX)) (PreH10 : (l_size_pre = (Zlength (input_l)))) (PreH11 : (problem_34_pre input_l )) (PreH12 : (0 <= i)) (PreH13 : (i <= l_size_pre)) (PreH14 : (0 <= output_size)) (PreH15 : (output_size <= i)) (PreH16 : (output_size = (Zlength (output_l)))) (PreH17 : (unique_first_loop input_l i output_l )) ,
  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (retval = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (list_not_contains (Znth i input_l 0) output_l ) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l i output_l ) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.full l_pre l_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p034_unique_partial_solve_wit_6_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= l_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (l_size_pre = (Zlength (input_l)))) (PreH7 : (problem_34_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= l_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_first_loop input_l i output_l )) ,
  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p034_unique_partial_solve_wit_6_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= l_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (l_size_pre = (Zlength (input_l)))) (PreH7 : (problem_34_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= l_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_first_loop input_l i output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_34_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_first_loop input_l i output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input_l )
.

Definition p034_unique_partial_solve_wit_6 := p034_unique_partial_solve_wit_6_pure -> p034_unique_partial_solve_wit_6_aux.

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
Axiom proof_of_p034_unique_safety_wit_1 : p034_unique_safety_wit_1.
Axiom proof_of_p034_unique_safety_wit_2 : p034_unique_safety_wit_2.
Axiom proof_of_p034_unique_safety_wit_3 : p034_unique_safety_wit_3.
Axiom proof_of_p034_unique_safety_wit_4 : p034_unique_safety_wit_4.
Axiom proof_of_p034_unique_safety_wit_5 : p034_unique_safety_wit_5.
Axiom proof_of_p034_unique_safety_wit_6 : p034_unique_safety_wit_6.
Axiom proof_of_p034_unique_safety_wit_7 : p034_unique_safety_wit_7.
Axiom proof_of_p034_unique_safety_wit_8 : p034_unique_safety_wit_8.
Axiom proof_of_p034_unique_safety_wit_9 : p034_unique_safety_wit_9.
Axiom proof_of_p034_unique_safety_wit_10 : p034_unique_safety_wit_10.
Axiom proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Axiom proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Axiom proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Axiom proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Axiom proof_of_p034_unique_partial_solve_wit_1 : p034_unique_partial_solve_wit_1.
Axiom proof_of_p034_unique_partial_solve_wit_2_pure : p034_unique_partial_solve_wit_2_pure.
Axiom proof_of_p034_unique_partial_solve_wit_2 : p034_unique_partial_solve_wit_2.
Axiom proof_of_p034_unique_partial_solve_wit_3 : p034_unique_partial_solve_wit_3.
Axiom proof_of_p034_unique_partial_solve_wit_4_pure : p034_unique_partial_solve_wit_4_pure.
Axiom proof_of_p034_unique_partial_solve_wit_4 : p034_unique_partial_solve_wit_4.
Axiom proof_of_p034_unique_partial_solve_wit_5 : p034_unique_partial_solve_wit_5.
Axiom proof_of_p034_unique_partial_solve_wit_6_pure : p034_unique_partial_solve_wit_6_pure.
Axiom proof_of_p034_unique_partial_solve_wit_6 : p034_unique_partial_solve_wit_6.

End VC_Correct.
