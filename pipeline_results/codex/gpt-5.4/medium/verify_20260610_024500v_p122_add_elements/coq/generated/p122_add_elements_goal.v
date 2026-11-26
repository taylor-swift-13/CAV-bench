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
Require Import p122_add_elements.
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

(*----- Function p122_add_elements -----*)

Definition p122_add_elements_safety_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p122_add_elements_safety_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p122_add_elements_safety_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ (99 <> (INT_MIN)) ”
.

Definition p122_add_elements_safety_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p122_add_elements_safety_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p122_add_elements_safety_wit_6 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) <= 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ ((s + (Znth i lv 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + (Znth i lv 0) )) ”
.

Definition p122_add_elements_safety_wit_7 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) > 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p122_add_elements_safety_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) < (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p122_add_elements_safety_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) <= 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "s" ) )) # Int  |-> (s + (Znth i lv 0) ))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p122_add_elements_entail_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (problem_122_spec lv 0 0 ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
.

Definition p122_add_elements_entail_wit_2_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) <= 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv (i + 1 ) (s + (Znth i lv 0) ) ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
.

Definition p122_add_elements_entail_wit_2_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) < (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv (i + 1 ) s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
.

Definition p122_add_elements_entail_wit_2_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) > 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv (i + 1 ) s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
.

Definition p122_add_elements_return_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ (i >= k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ (problem_122_spec lv k_pre s ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
.

Definition p122_add_elements_partial_solve_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (((arr + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr i 0 arr_size lv )
.

Definition p122_add_elements_partial_solve_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (((arr + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr i 0 arr_size lv )
.

Definition p122_add_elements_partial_solve_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (arr: Z) (s: Z) (arr_size: Z) (k: Z) (i: Z) ,
  “ ((Znth i lv 0) <= 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (IntArray.full arr arr_size lv )
|--
  “ ((Znth i lv 0) <= 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (problem_122_spec lv i s ) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (filtered_prefix_sum_bounded lv k_pre ) ”
  &&  (((arr + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr i 0 arr_size lv )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p122_add_elements_safety_wit_1 : p122_add_elements_safety_wit_1.
Axiom proof_of_p122_add_elements_safety_wit_2 : p122_add_elements_safety_wit_2.
Axiom proof_of_p122_add_elements_safety_wit_3 : p122_add_elements_safety_wit_3.
Axiom proof_of_p122_add_elements_safety_wit_4 : p122_add_elements_safety_wit_4.
Axiom proof_of_p122_add_elements_safety_wit_5 : p122_add_elements_safety_wit_5.
Axiom proof_of_p122_add_elements_safety_wit_6 : p122_add_elements_safety_wit_6.
Axiom proof_of_p122_add_elements_safety_wit_7 : p122_add_elements_safety_wit_7.
Axiom proof_of_p122_add_elements_safety_wit_8 : p122_add_elements_safety_wit_8.
Axiom proof_of_p122_add_elements_safety_wit_9 : p122_add_elements_safety_wit_9.
Axiom proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Axiom proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Axiom proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Axiom proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Axiom proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Axiom proof_of_p122_add_elements_partial_solve_wit_1 : p122_add_elements_partial_solve_wit_1.
Axiom proof_of_p122_add_elements_partial_solve_wit_2 : p122_add_elements_partial_solve_wit_2.
Axiom proof_of_p122_add_elements_partial_solve_wit_3 : p122_add_elements_partial_solve_wit_3.

End VC_Correct.
