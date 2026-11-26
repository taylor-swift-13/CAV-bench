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
Require Import p146_specialFilter.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p146_specialFilter -----*)

Definition p146_specialFilter_safety_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p146_specialFilter_safety_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p146_specialFilter_safety_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p146_specialFilter_safety_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
|--
  “ (((Znth i input_l 0) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p146_specialFilter_safety_wit_5 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p146_specialFilter_safety_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (10 < (Znth (i) (input_l) (0)))) (PreH10 : (0 <= last)) (PreH11 : (last <= 9)) (PreH12 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH13 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p146_specialFilter_safety_wit_7 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first >= 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((first <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p146_specialFilter_safety_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first >= 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p146_specialFilter_safety_wit_9 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first < 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((first <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p146_specialFilter_safety_wit_10 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first < 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p146_specialFilter_safety_wit_11 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first < 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p146_specialFilter_safety_wit_12 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((first % ( 2 ) ) = 1)) (PreH2 : (first < 10)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i < nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) (PreH11 : (10 < (Znth (i) (input_l) (0)))) (PreH12 : (0 <= last)) (PreH13 : (last <= 9)) (PreH14 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH15 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((last <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p146_specialFilter_safety_wit_13 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((first % ( 2 ) ) = 1)) (PreH2 : (first < 10)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i < nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) (PreH11 : (10 < (Znth (i) (input_l) (0)))) (PreH12 : (0 <= last)) (PreH13 : (last <= 9)) (PreH14 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH15 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p146_specialFilter_safety_wit_14 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((first % ( 2 ) ) = 1)) (PreH2 : (first < 10)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i < nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) (PreH11 : (10 < (Znth (i) (input_l) (0)))) (PreH12 : (0 <= last)) (PreH13 : (last <= 9)) (PreH14 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH15 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p146_specialFilter_safety_wit_15 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (first_addr_v: Z) (last_addr_v: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "first" ) )) # Int  |-> first_addr_v)
  **  ((( &( "last" ) )) # Int  |-> last_addr_v)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
) \/
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (first_addr_v: Z) (last_addr_v: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "first" ) )) # Int  |-> first_addr_v)
  **  ((( &( "last" ) )) # Int  |-> last_addr_v)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
).

Definition p146_specialFilter_safety_wit_15_split_goal_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (first_addr_v: Z) (last_addr_v: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "first" ) )) # Int  |-> first_addr_v)
  **  ((( &( "last" ) )) # Int  |-> last_addr_v)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((num + 1 ) <= INT_MAX) ”
.

Definition p146_specialFilter_safety_wit_15_split_goal_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (first_addr_v: Z) (last_addr_v: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "first" ) )) # Int  |-> first_addr_v)
  **  ((( &( "last" ) )) # Int  |-> last_addr_v)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p146_specialFilter_safety_wit_16 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (first_addr_v: Z) (last_addr_v: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "first" ) )) # Int  |-> first_addr_v)
  **  ((( &( "last" ) )) # Int  |-> last_addr_v)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p146_specialFilter_safety_wit_17 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix (i + 1 ) input_l num )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p146_specialFilter_entail_wit_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (special_filter_prefix 0 input_l 0 ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) ,
  TT && emp 
|--
  “ (special_filter_prefix 0 input_l 0 ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_1_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) ,
  (special_filter_prefix 0 input_l 0 )
.

Definition p146_specialFilter_entail_wit_2 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix i input_l num ) ” 
  &&  “ (10 < (Znth (i) (input_l) (0))) ” 
  &&  “ (0 <= ((Znth i input_l 0) % ( 10 ) )) ” 
  &&  “ (((Znth i input_l 0) % ( 10 ) ) <= 9) ” 
  &&  “ (((Znth i input_l 0) % ( 10 ) ) = ((Znth (i) (input_l) (0)) % ( 10 ) )) ” 
  &&  “ (first_digit_state (Znth (i) (input_l) (0)) (Znth i input_l 0) ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  TT && emp 
|--
  “ (first_digit_state (Znth (i) (input_l) (0)) (Znth i input_l 0) ) ” 
  &&  “ (((Znth i input_l 0) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((Znth i input_l 0) % ( 10 ) )) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_2_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (first_digit_state (Znth (i) (input_l) (0)) (Znth i input_l 0) )
.

Definition p146_specialFilter_entail_wit_2_split_goal_2 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (((Znth i input_l 0) % ( 10 ) ) <= 9)
.

Definition p146_specialFilter_entail_wit_2_split_goal_3 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (0 <= ((Znth i input_l 0) % ( 10 ) ))
.

Definition p146_specialFilter_entail_wit_3 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first >= 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix i input_l num ) ” 
  &&  “ (10 < (Znth (i) (input_l) (0))) ” 
  &&  “ (0 <= last) ” 
  &&  “ (last <= 9) ” 
  &&  “ (last = ((Znth (i) (input_l) (0)) % ( 10 ) )) ” 
  &&  “ (first_digit_state (Znth (i) (input_l) (0)) (first ÷ 10 ) ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first >= 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  TT && emp 
|--
  “ (first_digit_state (Znth (i) (input_l) (0)) (first ÷ 10 ) ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_3_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : (first >= 10)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i < nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) (PreH10 : (10 < (Znth (i) (input_l) (0)))) (PreH11 : (0 <= last)) (PreH12 : (last <= 9)) (PreH13 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH14 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (first_digit_state (Znth (i) (input_l) (0)) (first ÷ 10 ) )
.

Definition p146_specialFilter_entail_wit_4 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((last % ( 2 ) ) = 1)) (PreH2 : ((first % ( 2 ) ) = 1)) (PreH3 : (first < 10)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_146_pre input_l )) (PreH8 : (special_filter_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (special_filter_prefix i input_l num )) (PreH12 : (10 < (Znth (i) (input_l) (0)))) (PreH13 : (0 <= last)) (PreH14 : (last <= 9)) (PreH15 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH16 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix i input_l num ) ” 
  &&  “ (special_number_c (Znth (i) (input_l) (0)) ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((last % ( 2 ) ) = 1)) (PreH2 : ((first % ( 2 ) ) = 1)) (PreH3 : (first < 10)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_146_pre input_l )) (PreH8 : (special_filter_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (special_filter_prefix i input_l num )) (PreH12 : (10 < (Znth (i) (input_l) (0)))) (PreH13 : (0 <= last)) (PreH14 : (last <= 9)) (PreH15 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH16 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  TT && emp 
|--
  “ (special_number_c (Znth (i) (input_l) (0)) ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_4_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((last % ( 2 ) ) = 1)) (PreH2 : ((first % ( 2 ) ) = 1)) (PreH3 : (first < 10)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_146_pre input_l )) (PreH8 : (special_filter_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (special_filter_prefix i input_l num )) (PreH12 : (10 < (Znth (i) (input_l) (0)))) (PreH13 : (0 <= last)) (PreH14 : (last <= 9)) (PreH15 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH16 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (special_number_c (Znth (i) (input_l) (0)) )
.

Definition p146_specialFilter_entail_wit_5_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix (i + 1 ) input_l (num + 1 ) ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  TT && emp 
|--
  “ (special_filter_prefix (i + 1 ) input_l (num + 1 ) ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_5_1_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix i input_l num )) (PreH9 : (special_number_c (Znth (i) (input_l) (0)) )) ,
  (special_filter_prefix (i + 1 ) input_l (num + 1 ) )
.

Definition p146_specialFilter_entail_wit_5_2 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((first % ( 2 ) ) <> 1)) (PreH2 : (first < 10)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i < nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) (PreH11 : (10 < (Znth (i) (input_l) (0)))) (PreH12 : (0 <= last)) (PreH13 : (last <= 9)) (PreH14 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH15 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((first % ( 2 ) ) <> 1)) (PreH2 : (first < 10)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i < nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) (PreH11 : (10 < (Znth (i) (input_l) (0)))) (PreH12 : (0 <= last)) (PreH13 : (last <= 9)) (PreH14 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH15 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  TT && emp 
|--
  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_5_2_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((first % ( 2 ) ) <> 1)) (PreH2 : (first < 10)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i < nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) (PreH11 : (10 < (Znth (i) (input_l) (0)))) (PreH12 : (0 <= last)) (PreH13 : (last <= 9)) (PreH14 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH15 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (special_filter_prefix (i + 1 ) input_l num )
.

Definition p146_specialFilter_entail_wit_5_3 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((last % ( 2 ) ) <> 1)) (PreH2 : ((first % ( 2 ) ) = 1)) (PreH3 : (first < 10)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_146_pre input_l )) (PreH8 : (special_filter_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (special_filter_prefix i input_l num )) (PreH12 : (10 < (Znth (i) (input_l) (0)))) (PreH13 : (0 <= last)) (PreH14 : (last <= 9)) (PreH15 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH16 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((last % ( 2 ) ) <> 1)) (PreH2 : ((first % ( 2 ) ) = 1)) (PreH3 : (first < 10)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_146_pre input_l )) (PreH8 : (special_filter_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (special_filter_prefix i input_l num )) (PreH12 : (10 < (Znth (i) (input_l) (0)))) (PreH13 : (0 <= last)) (PreH14 : (last <= 9)) (PreH15 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH16 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  TT && emp 
|--
  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_5_3_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (first: Z) (last: Z) (num: Z) (i: Z) (PreH1 : ((last % ( 2 ) ) <> 1)) (PreH2 : ((first % ( 2 ) ) = 1)) (PreH3 : (first < 10)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_146_pre input_l )) (PreH8 : (special_filter_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (special_filter_prefix i input_l num )) (PreH12 : (10 < (Znth (i) (input_l) (0)))) (PreH13 : (0 <= last)) (PreH14 : (last <= 9)) (PreH15 : (last = ((Znth (i) (input_l) (0)) % ( 10 ) ))) (PreH16 : (first_digit_state (Znth (i) (input_l) (0)) first )) ,
  (special_filter_prefix (i + 1 ) input_l num )
.

Definition p146_specialFilter_entail_wit_6_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix (i + 1 ) input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p146_specialFilter_entail_wit_6_2 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) <= 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) <= 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  TT && emp 
|--
  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  emp
).

Definition p146_specialFilter_entail_wit_6_2_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) <= 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (special_filter_prefix (i + 1 ) input_l num )
.

Definition p146_specialFilter_entail_wit_7 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (i: Z) (num: Z) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_146_pre input_l )) (PreH5 : (special_filter_int_range input_l )) (PreH6 : (0 <= i)) (PreH7 : (i < nums_size_pre)) (PreH8 : (special_filter_prefix (i + 1 ) input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ (special_filter_prefix (i + 1 ) input_l num ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p146_specialFilter_return_wit_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (problem_146_spec input_l num ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) ,
  TT && emp 
|--
  “ (problem_146_spec input_l num ) ”
  &&  emp
).

Definition p146_specialFilter_return_wit_1_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) ,
  (problem_146_spec input_l num )
.

Definition p146_specialFilter_partial_solve_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_146_pre input_l )) (PreH6 : (special_filter_int_range input_l )) (PreH7 : (0 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (special_filter_prefix i input_l num ) ”
  &&  (((nums_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
.

Definition p146_specialFilter_partial_solve_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((Znth i input_l 0) > 10) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (special_filter_prefix i input_l num ) ”
  &&  (((nums_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
.

Definition p146_specialFilter_partial_solve_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (num: Z) (i: Z) (PreH1 : ((Znth i input_l 0) > 10)) (PreH2 : (i < nums_size_pre)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_146_pre input_l )) (PreH7 : (special_filter_int_range input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (special_filter_prefix i input_l num )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((Znth i input_l 0) > 10) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_146_pre input_l ) ” 
  &&  “ (special_filter_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (special_filter_prefix i input_l num ) ”
  &&  (((nums_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p146_specialFilter_safety_wit_1 : p146_specialFilter_safety_wit_1.
Axiom proof_of_p146_specialFilter_safety_wit_2 : p146_specialFilter_safety_wit_2.
Axiom proof_of_p146_specialFilter_safety_wit_3 : p146_specialFilter_safety_wit_3.
Axiom proof_of_p146_specialFilter_safety_wit_4 : p146_specialFilter_safety_wit_4.
Axiom proof_of_p146_specialFilter_safety_wit_5 : p146_specialFilter_safety_wit_5.
Axiom proof_of_p146_specialFilter_safety_wit_6 : p146_specialFilter_safety_wit_6.
Axiom proof_of_p146_specialFilter_safety_wit_7 : p146_specialFilter_safety_wit_7.
Axiom proof_of_p146_specialFilter_safety_wit_8 : p146_specialFilter_safety_wit_8.
Axiom proof_of_p146_specialFilter_safety_wit_9 : p146_specialFilter_safety_wit_9.
Axiom proof_of_p146_specialFilter_safety_wit_10 : p146_specialFilter_safety_wit_10.
Axiom proof_of_p146_specialFilter_safety_wit_11 : p146_specialFilter_safety_wit_11.
Axiom proof_of_p146_specialFilter_safety_wit_12 : p146_specialFilter_safety_wit_12.
Axiom proof_of_p146_specialFilter_safety_wit_13 : p146_specialFilter_safety_wit_13.
Axiom proof_of_p146_specialFilter_safety_wit_14 : p146_specialFilter_safety_wit_14.
Axiom proof_of_p146_specialFilter_safety_wit_15 : p146_specialFilter_safety_wit_15.
Axiom proof_of_p146_specialFilter_safety_wit_16 : p146_specialFilter_safety_wit_16.
Axiom proof_of_p146_specialFilter_safety_wit_17 : p146_specialFilter_safety_wit_17.
Axiom proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Axiom proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Axiom proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Axiom proof_of_p146_specialFilter_entail_wit_4 : p146_specialFilter_entail_wit_4.
Axiom proof_of_p146_specialFilter_entail_wit_5_1 : p146_specialFilter_entail_wit_5_1.
Axiom proof_of_p146_specialFilter_entail_wit_5_2 : p146_specialFilter_entail_wit_5_2.
Axiom proof_of_p146_specialFilter_entail_wit_5_3 : p146_specialFilter_entail_wit_5_3.
Axiom proof_of_p146_specialFilter_entail_wit_6_1 : p146_specialFilter_entail_wit_6_1.
Axiom proof_of_p146_specialFilter_entail_wit_6_2 : p146_specialFilter_entail_wit_6_2.
Axiom proof_of_p146_specialFilter_entail_wit_7 : p146_specialFilter_entail_wit_7.
Axiom proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Axiom proof_of_p146_specialFilter_partial_solve_wit_1 : p146_specialFilter_partial_solve_wit_1.
Axiom proof_of_p146_specialFilter_partial_solve_wit_2 : p146_specialFilter_partial_solve_wit_2.
Axiom proof_of_p146_specialFilter_partial_solve_wit_3 : p146_specialFilter_partial_solve_wit_3.

End VC_Correct.
