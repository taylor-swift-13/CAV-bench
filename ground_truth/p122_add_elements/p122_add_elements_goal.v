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

(*----- Function p122_add_elements -----*)

Definition p122_add_elements_safety_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre <= arr_size_pre)) (PreH5 : (arr_size_pre = (Zlength (lv)))) (PreH6 : (problem_122_pre lv k_pre )) (PreH7 : (sum_two_digit_int_range k_pre lv )) ,
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p122_add_elements_safety_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre <= arr_size_pre)) (PreH5 : (arr_size_pre = (Zlength (lv)))) (PreH6 : (problem_122_pre lv k_pre )) (PreH7 : (sum_two_digit_int_range k_pre lv )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p122_add_elements_safety_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : (i < k_pre)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (lv)))) (PreH7 : (problem_122_pre lv k_pre )) (PreH8 : (sum_two_digit_int_range k_pre lv )) (PreH9 : (0 <= i)) (PreH10 : (i <= k_pre)) (PreH11 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ (99 <> (INT_MIN)) ”
.

Definition p122_add_elements_safety_wit_4 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : (i < k_pre)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (lv)))) (PreH7 : (problem_122_pre lv k_pre )) (PreH8 : (sum_two_digit_int_range k_pre lv )) (PreH9 : (0 <= i)) (PreH10 : (i <= k_pre)) (PreH11 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p122_add_elements_safety_wit_5 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) >= (-99))) (PreH2 : (i < k_pre)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (lv)))) (PreH8 : (problem_122_pre lv k_pre )) (PreH9 : (sum_two_digit_int_range k_pre lv )) (PreH10 : (0 <= i)) (PreH11 : (i <= k_pre)) (PreH12 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p122_add_elements_safety_wit_6 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ ((s + (Znth i lv 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + (Znth i lv 0) )) ”
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ ((s + (Znth i lv 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (s + (Znth i lv 0) )) ”
).

Definition p122_add_elements_safety_wit_6_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ ((s + (Znth i lv 0) ) <= INT_MAX) ”
.

Definition p122_add_elements_safety_wit_6_split_goal_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ ((INT_MIN) <= (s + (Znth i lv 0) )) ”
.

Definition p122_add_elements_safety_wit_7 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> (s + (Znth i lv 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p122_add_elements_safety_wit_8 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) < (-99))) (PreH2 : (i < k_pre)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (lv)))) (PreH8 : (problem_122_pre lv k_pre )) (PreH9 : (sum_two_digit_int_range k_pre lv )) (PreH10 : (0 <= i)) (PreH11 : (i <= k_pre)) (PreH12 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p122_add_elements_safety_wit_9 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) > 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Int  |-> s)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p122_add_elements_entail_wit_1 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre <= arr_size_pre)) (PreH5 : (arr_size_pre = (Zlength (lv)))) (PreH6 : (problem_122_pre lv k_pre )) (PreH7 : (sum_two_digit_int_range k_pre lv )) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 = (sum_two_digit_upto (0) (lv))) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre <= arr_size_pre)) (PreH5 : (arr_size_pre = (Zlength (lv)))) (PreH6 : (problem_122_pre lv k_pre )) (PreH7 : (sum_two_digit_int_range k_pre lv )) ,
  TT && emp 
|--
  “ (0 = (sum_two_digit_upto (0) (lv))) ”
  &&  emp
).

Definition p122_add_elements_entail_wit_1_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre <= arr_size_pre)) (PreH5 : (arr_size_pre = (Zlength (lv)))) (PreH6 : (problem_122_pre lv k_pre )) (PreH7 : (sum_two_digit_int_range k_pre lv )) ,
  (0 = (sum_two_digit_upto (0) (lv)))
.

Definition p122_add_elements_entail_wit_2_1 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k_pre) ” 
  &&  “ ((s + (Znth i lv 0) ) = (sum_two_digit_upto ((i + 1 )) (lv))) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  TT && emp 
|--
  “ ((s + (Znth i lv 0) ) = (sum_two_digit_upto ((i + 1 )) (lv))) ”
  &&  emp
).

Definition p122_add_elements_entail_wit_2_1_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  ((s + (Znth i lv 0) ) = (sum_two_digit_upto ((i + 1 )) (lv)))
.

Definition p122_add_elements_entail_wit_2_2 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) < (-99))) (PreH2 : (i < k_pre)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (lv)))) (PreH8 : (problem_122_pre lv k_pre )) (PreH9 : (sum_two_digit_int_range k_pre lv )) (PreH10 : (0 <= i)) (PreH11 : (i <= k_pre)) (PreH12 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k_pre) ” 
  &&  “ (s = (sum_two_digit_upto ((i + 1 )) (lv))) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) < (-99))) (PreH2 : (i < k_pre)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (lv)))) (PreH8 : (problem_122_pre lv k_pre )) (PreH9 : (sum_two_digit_int_range k_pre lv )) (PreH10 : (0 <= i)) (PreH11 : (i <= k_pre)) (PreH12 : (s = (sum_two_digit_upto (i) (lv)))) ,
  TT && emp 
|--
  “ (s = (sum_two_digit_upto ((i + 1 )) (lv))) ”
  &&  emp
).

Definition p122_add_elements_entail_wit_2_2_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) < (-99))) (PreH2 : (i < k_pre)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (lv)))) (PreH8 : (problem_122_pre lv k_pre )) (PreH9 : (sum_two_digit_int_range k_pre lv )) (PreH10 : (0 <= i)) (PreH11 : (i <= k_pre)) (PreH12 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (s = (sum_two_digit_upto ((i + 1 )) (lv)))
.

Definition p122_add_elements_entail_wit_2_3 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) > 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= k_pre) ” 
  &&  “ (s = (sum_two_digit_upto ((i + 1 )) (lv))) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) > 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  TT && emp 
|--
  “ (s = (sum_two_digit_upto ((i + 1 )) (lv))) ”
  &&  emp
).

Definition p122_add_elements_entail_wit_2_3_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) > 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (s = (sum_two_digit_upto ((i + 1 )) (lv)))
.

Definition p122_add_elements_return_wit_1 := 
(
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : (i >= k_pre)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (lv)))) (PreH7 : (problem_122_pre lv k_pre )) (PreH8 : (sum_two_digit_int_range k_pre lv )) (PreH9 : (0 <= i)) (PreH10 : (i <= k_pre)) (PreH11 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (problem_122_spec lv k_pre s ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
) \/
(
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : (i >= k_pre)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (lv)))) (PreH7 : (problem_122_pre lv k_pre )) (PreH8 : (sum_two_digit_int_range k_pre lv )) (PreH9 : (0 <= i)) (PreH10 : (i <= k_pre)) (PreH11 : (s = (sum_two_digit_upto (i) (lv)))) ,
  TT && emp 
|--
  “ (problem_122_spec lv k_pre s ) ”
  &&  emp
).

Definition p122_add_elements_return_wit_1_split_goal_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : (i >= k_pre)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (lv)))) (PreH7 : (problem_122_pre lv k_pre )) (PreH8 : (sum_two_digit_int_range k_pre lv )) (PreH9 : (0 <= i)) (PreH10 : (i <= k_pre)) (PreH11 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (problem_122_spec lv k_pre s )
.

Definition p122_add_elements_partial_solve_wit_1 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : (i < k_pre)) (PreH2 : (1 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre <= arr_size_pre)) (PreH6 : (arr_size_pre = (Zlength (lv)))) (PreH7 : (problem_122_pre lv k_pre )) (PreH8 : (sum_two_digit_int_range k_pre lv )) (PreH9 : (0 <= i)) (PreH10 : (i <= k_pre)) (PreH11 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (i < k_pre) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (s = (sum_two_digit_upto (i) (lv))) ”
  &&  (((arr_pre + (i * sizeof(INT)))) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre lv )
.

Definition p122_add_elements_partial_solve_wit_2 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) >= (-99))) (PreH2 : (i < k_pre)) (PreH3 : (1 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre <= arr_size_pre)) (PreH7 : (arr_size_pre = (Zlength (lv)))) (PreH8 : (problem_122_pre lv k_pre )) (PreH9 : (sum_two_digit_int_range k_pre lv )) (PreH10 : (0 <= i)) (PreH11 : (i <= k_pre)) (PreH12 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k_pre) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (s = (sum_two_digit_upto (i) (lv))) ”
  &&  (((arr_pre + (i * sizeof(INT)))) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre lv )
.

Definition p122_add_elements_partial_solve_wit_3 := 
forall (k_pre: Z) (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (s: Z) (i: Z) (PreH1 : ((Znth i lv 0) <= 99)) (PreH2 : ((Znth i lv 0) >= (-99))) (PreH3 : (i < k_pre)) (PreH4 : (1 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre <= arr_size_pre)) (PreH8 : (arr_size_pre = (Zlength (lv)))) (PreH9 : (problem_122_pre lv k_pre )) (PreH10 : (sum_two_digit_int_range k_pre lv )) (PreH11 : (0 <= i)) (PreH12 : (i <= k_pre)) (PreH13 : (s = (sum_two_digit_upto (i) (lv)))) ,
  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ ((Znth i lv 0) <= 99) ” 
  &&  “ ((Znth i lv 0) >= (-99)) ” 
  &&  “ (i < k_pre) ” 
  &&  “ (1 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_122_pre lv k_pre ) ” 
  &&  “ (sum_two_digit_int_range k_pre lv ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= k_pre) ” 
  &&  “ (s = (sum_two_digit_upto (i) (lv))) ”
  &&  (((arr_pre + (i * sizeof(INT)))) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre lv )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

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
