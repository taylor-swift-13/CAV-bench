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
Require Import p104_unique_digits.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function has_only_odd_digits_int -----*)

Definition has_only_odd_digits_int_safety_wit_1 := 
forall (value_pre: Z) (PreH1 : (0 < value_pre)) (PreH2 : (value_pre < INT_MAX)) ,
  ((( &( "u" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> value_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition has_only_odd_digits_int_safety_wit_2 := 
forall (value_pre: Z) (PreH1 : (0 < value_pre)) (PreH2 : (value_pre < INT_MAX)) ,
  ((( &( "u" ) )) # Int  |-> 1)
  **  ((( &( "num" ) )) # Int  |-> value_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_only_odd_digits_int_safety_wit_3 := 
forall (value_pre: Z) (PreH1 : (value_pre = 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  ((( &( "u" ) )) # Int  |-> 1)
  **  ((( &( "num" ) )) # Int  |-> value_pre)
  **  ((( &( "value" ) )) # Int  |-> value_pre)
|--
  “ False ”
.

Definition has_only_odd_digits_int_safety_wit_4 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (0 < value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (0 <= num)) (PreH4 : (num <= value_pre)) (PreH5 : (u = 0)) (PreH6 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_only_odd_digits_int_safety_wit_5 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (0 < value_pre)) (PreH2 : (value_pre < INT_MAX)) (PreH3 : (0 <= num)) (PreH4 : (num <= value_pre)) (PreH5 : (u = 1)) (PreH6 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_only_odd_digits_int_safety_wit_6 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u = 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 1)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ False ”
.

Definition has_only_odd_digits_int_safety_wit_7 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u <> 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 0)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ False ”
.

Definition has_only_odd_digits_int_safety_wit_8 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u <> 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 1)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition has_only_odd_digits_int_safety_wit_9 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u <> 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 1)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition has_only_odd_digits_int_safety_wit_10 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u <> 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 1)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_only_odd_digits_int_safety_wit_11 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_only_odd_digits_int_safety_wit_12 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> 0)
|--
  “ ((num <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition has_only_odd_digits_int_safety_wit_13 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> 0)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition has_only_odd_digits_int_safety_wit_14 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ ((num <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition has_only_odd_digits_int_safety_wit_15 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((( &( "value" ) )) # Int  |-> value_pre)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "u" ) )) # Int  |-> u)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition has_only_odd_digits_int_entail_wit_1 := 
(
forall (value_pre: Z) (PreH1 : (value_pre <> 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (value_pre <= value_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (odd_digit_scan_state value_pre value_pre 1 ) ”
  &&  emp
) \/
(
forall (value_pre: Z) (PreH1 : (value_pre <> 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  TT && emp 
|--
  “ (odd_digit_scan_state value_pre value_pre 1 ) ”
  &&  emp
).

Definition has_only_odd_digits_int_entail_wit_1_split_goal_1 := 
forall (value_pre: Z) (PreH1 : (value_pre <> 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) ,
  (odd_digit_scan_state value_pre value_pre 1 )
.

Definition has_only_odd_digits_int_entail_wit_2_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 1)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (num <= 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 1) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp
.

Definition has_only_odd_digits_int_entail_wit_2_2 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 0)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (num <= 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 0) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp
.

Definition has_only_odd_digits_int_entail_wit_2_3 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u = 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 0)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (u = 0) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 0) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp
.

Definition has_only_odd_digits_int_entail_wit_2_4 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u = 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 1)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  (“ (num <= 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 1) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp)
  ||
  (“ (num <= 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 0) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp)
  ||
  (“ (u = 0) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 0) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp)
.

Definition has_only_odd_digits_int_entail_wit_3_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u <> 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 0)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (u <> 0) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 1) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp
.

Definition has_only_odd_digits_int_entail_wit_3_2 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u <> 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 1)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (u <> 0) ” 
  &&  “ (num > 0) ” 
  &&  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= value_pre) ” 
  &&  “ (u = 1) ” 
  &&  “ (odd_digit_scan_state value_pre num u ) ”
  &&  emp
.

Definition has_only_odd_digits_int_entail_wit_4_1 := 
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= (num ÷ 10 )) ” 
  &&  “ ((num ÷ 10 ) <= value_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (odd_digit_scan_state value_pre (num ÷ 10 ) 0 ) ”
  &&  emp
) \/
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (odd_digit_scan_state value_pre (num ÷ 10 ) 0 ) ” 
  &&  “ ((num ÷ 10 ) <= value_pre) ” 
  &&  “ (0 <= (num ÷ 10 )) ”
  &&  emp
).

Definition has_only_odd_digits_int_entail_wit_4_1_split_goal_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  (odd_digit_scan_state value_pre (num ÷ 10 ) 0 )
.

Definition has_only_odd_digits_int_entail_wit_4_1_split_goal_2 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((num ÷ 10 ) <= value_pre)
.

Definition has_only_odd_digits_int_entail_wit_4_1_split_goal_3 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) = 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  (0 <= (num ÷ 10 ))
.

Definition has_only_odd_digits_int_entail_wit_4_2 := 
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (0 < value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ (0 <= (num ÷ 10 )) ” 
  &&  “ ((num ÷ 10 ) <= value_pre) ” 
  &&  “ (u = 1) ” 
  &&  “ (odd_digit_scan_state value_pre (num ÷ 10 ) u ) ”
  &&  emp
) \/
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (odd_digit_scan_state value_pre (num ÷ 10 ) 1 ) ” 
  &&  “ ((num ÷ 10 ) <= value_pre) ” 
  &&  “ (0 <= (num ÷ 10 )) ”
  &&  emp
).

Definition has_only_odd_digits_int_entail_wit_4_2_split_goal_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  (odd_digit_scan_state value_pre (num ÷ 10 ) 1 )
.

Definition has_only_odd_digits_int_entail_wit_4_2_split_goal_2 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  ((num ÷ 10 ) <= value_pre)
.

Definition has_only_odd_digits_int_entail_wit_4_2_split_goal_3 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : ((num % ( 2 ) ) <> 0)) (PreH2 : (u <> 0)) (PreH3 : (num > 0)) (PreH4 : (0 < value_pre)) (PreH5 : (value_pre < INT_MAX)) (PreH6 : (0 <= num)) (PreH7 : (num <= value_pre)) (PreH8 : (u = 1)) (PreH9 : (odd_digit_scan_state value_pre num u )) ,
  (0 <= (num ÷ 10 ))
.

Definition has_only_odd_digits_int_return_wit_1 := 
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 1)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (u <> 0) ” 
  &&  “ (only_odd_digits value_pre ) ”
  &&  emp
) \/
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 1)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (only_odd_digits value_pre ) ”
  &&  emp
).

Definition has_only_odd_digits_int_return_wit_1_split_goal_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 1)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  (only_odd_digits value_pre )
.

Definition has_only_odd_digits_int_return_wit_2 := 
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 0)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (u = 0) ” 
  &&  “ (has_even_digit value_pre ) ”
  &&  emp
) \/
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 0)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (has_even_digit value_pre ) ”
  &&  emp
).

Definition has_only_odd_digits_int_return_wit_2_split_goal_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < value_pre)) (PreH3 : (value_pre < INT_MAX)) (PreH4 : (0 <= num)) (PreH5 : (num <= value_pre)) (PreH6 : (u = 0)) (PreH7 : (odd_digit_scan_state value_pre num u )) ,
  (has_even_digit value_pre )
.

Definition has_only_odd_digits_int_return_wit_3 := 
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u = 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 0)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (u = 0) ” 
  &&  “ (has_even_digit value_pre ) ”
  &&  emp
) \/
(
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u = 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 0)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  TT && emp 
|--
  “ (has_even_digit value_pre ) ”
  &&  emp
).

Definition has_only_odd_digits_int_return_wit_3_split_goal_1 := 
forall (value_pre: Z) (u: Z) (num: Z) (PreH1 : (u = 0)) (PreH2 : (num > 0)) (PreH3 : (0 < value_pre)) (PreH4 : (value_pre < INT_MAX)) (PreH5 : (0 <= num)) (PreH6 : (num <= value_pre)) (PreH7 : (u = 0)) (PreH8 : (odd_digit_scan_state value_pre num u )) ,
  (has_even_digit value_pre )
.

(*----- Function p104_unique_digits -----*)

Definition p104_unique_digits_safety_wit_1 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= x_size_pre)) (PreH3 : (x_size_pre < INT_MAX)) (PreH4 : (x_size_pre = (Zlength (input_l)))) (PreH5 : (problem_104_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  (IntArray.full x_pre x_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p104_unique_digits_safety_wit_2 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 x_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  (IntArray.full x_pre x_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p104_unique_digits_safety_wit_3 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 x_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  (IntArray.full x_pre x_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p104_unique_digits_safety_wit_4 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval = 0)) ,
  ((( &( "u" ) )) # Int  |-> retval)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ False ”
.

Definition p104_unique_digits_safety_wit_5 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  ((( &( "u" ) )) # Int  |-> retval)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ False ”
.

Definition p104_unique_digits_safety_wit_6 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) x_size_pre )
  **  ((( &( "u" ) )) # Int  |-> retval)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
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

Definition p104_unique_digits_safety_wit_7 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) x_size_pre )
  **  ((( &( "u" ) )) # Int  |-> retval)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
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

Definition p104_unique_digits_safety_wit_8 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) x_size_pre )
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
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

Definition p104_unique_digits_safety_wit_9 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval = 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p104_unique_digits_safety_wit_10 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= x_size_pre)) (PreH9 : (output_size = (Zlength (output_l)))) (PreH10 : (unique_digits_prefix input_l x_size_pre output_l )) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> x_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p104_unique_digits_entail_wit_1 := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) ,
  (IntArray.undef_full retval_2 x_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full x_pre x_size_pre input_l )
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l 0 output_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 x_size_pre )
) \/
(
forall (x_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) ,
  TT && emp 
|--
  “ (unique_digits_prefix input_l 0 (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p104_unique_digits_entail_wit_1_split_goal_1 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) ,
  (unique_digits_prefix input_l 0 (@nil Z) )
.

Definition p104_unique_digits_entail_wit_1_split_goal_2 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p104_unique_digits_entail_wit_2_1 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval = 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (retval = 0) ” 
  &&  “ (has_even_digit (Znth i input_l 0) ) ” 
  &&  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ” 
  &&  “ (retval = 0) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
.

Definition p104_unique_digits_entail_wit_2_2 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval = 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (retval = 0) ” 
  &&  “ (has_even_digit (Znth i input_l 0) ) ” 
  &&  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ” 
  &&  “ (retval = 0) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
.

Definition p104_unique_digits_entail_wit_3_1 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (retval <> 0) ” 
  &&  “ (only_odd_digits (Znth i input_l 0) ) ” 
  &&  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ” 
  &&  “ (retval <> 0) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
.

Definition p104_unique_digits_entail_wit_3_2 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (retval <> 0) ” 
  &&  “ (only_odd_digits (Znth i input_l 0) ) ” 
  &&  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ” 
  &&  “ (retval <> 0) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
.

Definition p104_unique_digits_entail_wit_4_1 := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval <> 0)) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) x_size_pre )
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= x_size_pre) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l (i + 1 ) output_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) x_size_pre )
) \/
(
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval <> 0)) ,
  TT && emp 
|--
  “ (unique_digits_prefix input_l (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition p104_unique_digits_entail_wit_4_1_split_goal_1 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval <> 0)) ,
  (unique_digits_prefix input_l (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
.

Definition p104_unique_digits_entail_wit_4_1_split_goal_2 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval <> 0)) ,
  ((output_size + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))))))
.

Definition p104_unique_digits_entail_wit_4_2 := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval = 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l (i + 1 ) output_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
) \/
(
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval = 0)) ,
  TT && emp 
|--
  “ (unique_digits_prefix input_l (i + 1 ) output_l_2 ) ”
  &&  emp
).

Definition p104_unique_digits_entail_wit_4_2_split_goal_1 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (has_even_digit (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l_2)))) (PreH15 : (unique_digits_prefix input_l i output_l_2 )) (PreH16 : (retval = 0)) ,
  (unique_digits_prefix input_l (i + 1 ) output_l_2 )
.

Definition p104_unique_digits_entail_wit_5 := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= x_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= x_size_pre)) (PreH5 : (x_size_pre < INT_MAX)) (PreH6 : (x_size_pre = (Zlength (input_l)))) (PreH7 : (problem_104_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= x_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l_2)))) (PreH13 : (unique_digits_prefix input_l i output_l_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= x_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l x_size_pre output_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> x_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
) \/
(
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= x_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= x_size_pre)) (PreH5 : (x_size_pre < INT_MAX)) (PreH6 : (x_size_pre = (Zlength (input_l)))) (PreH7 : (problem_104_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= x_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l_2)))) (PreH13 : (unique_digits_prefix input_l i output_l_2 )) ,
  TT && emp 
|--
  “ (unique_digits_prefix input_l x_size_pre output_l_2 ) ”
  &&  emp
).

Definition p104_unique_digits_entail_wit_5_split_goal_1 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i >= x_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= x_size_pre)) (PreH5 : (x_size_pre < INT_MAX)) (PreH6 : (x_size_pre = (Zlength (input_l)))) (PreH7 : (problem_104_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= x_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l_2)))) (PreH13 : (unique_digits_prefix input_l i output_l_2 )) ,
  (unique_digits_prefix input_l x_size_pre output_l_2 )
.

Definition p104_unique_digits_entail_wit_6 := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (output_size = (Zlength (sorted_l_2)))) (PreH2 : (x_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= output_size)) (PreH4 : (output_size <= x_size_pre)) (PreH5 : (0 <= x_size_pre)) (PreH6 : (x_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (output_size) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation output_l_2 sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= x_size_pre)) (PreH13 : (x_size_pre < INT_MAX)) (PreH14 : (x_size_pre = (Zlength (input_l)))) (PreH15 : (problem_104_pre input_l )) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= x_size_pre)) (PreH18 : (output_size = (Zlength (output_l_2)))) (PreH19 : (unique_digits_prefix input_l x_size_pre output_l_2 )) ,
  (IntArray.full data x_size_pre sorted_full_l )
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (data_l: (@list Z))  (sorted_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= x_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (output_size = (Zlength (sorted_l))) ” 
  &&  “ (x_size_pre = (Zlength (data_l))) ” 
  &&  “ ((sublist (0) (output_size) (data_l)) = sorted_l) ” 
  &&  “ (unique_digits_prefix input_l x_size_pre output_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation output_l sorted_l ) ” 
  &&  “ (problem_104_spec input_l sorted_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full data x_size_pre data_l )
) \/
(
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (data: Z) (output_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (output_size = (Zlength (sorted_l_2)))) (PreH2 : (x_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= output_size)) (PreH4 : (output_size <= x_size_pre)) (PreH5 : (0 <= x_size_pre)) (PreH6 : (x_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (output_size) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation output_l_2 sorted_l_2 )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= x_size_pre)) (PreH13 : (x_size_pre < INT_MAX)) (PreH14 : (x_size_pre = (Zlength (input_l)))) (PreH15 : (problem_104_pre input_l )) (PreH16 : (0 <= output_size)) (PreH17 : (output_size <= x_size_pre)) (PreH18 : (output_size = (Zlength (output_l_2)))) (PreH19 : (unique_digits_prefix input_l x_size_pre output_l_2 )) ,
  TT && emp 
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (Zlength (sorted_full_l))) ” 
  &&  “ ((Zlength (sorted_full_l)) < INT_MAX) ” 
  &&  “ (0 <= (Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l)))) <= (Zlength (sorted_full_l))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l)))) = (Zlength (output_l))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l)))) = (Zlength ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l))))) ” 
  &&  “ (unique_digits_prefix input_l (Zlength (sorted_full_l)) output_l ) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l)) ) ” 
  &&  “ (Permutation output_l (sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l)) ) ” 
  &&  “ (problem_104_spec input_l (sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l_2))) (sorted_full_l))))) (sorted_full_l)) ) ”
  &&  emp
).

Definition p104_unique_digits_return_wit_1 := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.full data_2 x_size_pre data_l_2 )
|--
  EX (data_l: (@list Z))  (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= x_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (x_size_pre = (Zlength (data_l))) ” 
  &&  “ ((sublist (0) (output_size) (data_l)) = output_l) ” 
  &&  “ (problem_104_spec input_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full data x_size_pre data_l )
  **  (IntArray.full x_pre x_size_pre input_l )
) \/
(
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  TT && emp 
|--
  “ (problem_104_spec input_l (sublist (0) ((Zlength (output_l))) (data_l_2)) ) ” 
  &&  “ ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) (data_l_2)) = (sublist (0) ((Zlength (output_l))) (data_l_2))) ” 
  &&  “ ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))) <= x_size_pre) ” 
  &&  “ (0 <= (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ” 
  &&  “ (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) ”
  &&  emp
).

Definition p104_unique_digits_return_wit_1_split_goal_1 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  (problem_104_spec input_l (sublist (0) ((Zlength (output_l))) (data_l_2)) )
.

Definition p104_unique_digits_return_wit_1_split_goal_2 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  ((sublist (0) ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2))))) (data_l_2)) = (sublist (0) ((Zlength (output_l))) (data_l_2)))
.

Definition p104_unique_digits_return_wit_1_split_goal_3 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  ((Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))) <= x_size_pre)
.

Definition p104_unique_digits_return_wit_1_split_goal_4 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  (0 <= (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p104_unique_digits_return_wit_1_split_goal_5 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p104_unique_digits_return_wit_1_split_goal_6 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p104_unique_digits_return_wit_1_split_goal_7 := 
forall (x_size_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_l_2: (@list Z)) (sorted_l: (@list Z)) (data_l_2: (@list Z)) (out: Z) (data_2: Z) (output_size_2: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size_2)) (PreH8 : (output_size_2 <= x_size_pre)) (PreH9 : (output_size_2 = (Zlength (output_l_2)))) (PreH10 : (output_size_2 = (Zlength (sorted_l)))) (PreH11 : (x_size_pre = (Zlength (data_l_2)))) (PreH12 : ((sublist (0) (output_size_2) (data_l_2)) = sorted_l)) (PreH13 : (unique_digits_prefix input_l x_size_pre output_l_2 )) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : (Permutation output_l_2 sorted_l )) (PreH16 : (problem_104_spec input_l sorted_l )) ,
  (output_size_2 = (Zlength ((sublist (0) ((Zlength (output_l))) (data_l_2)))))
.

Definition p104_unique_digits_partial_solve_wit_1 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= x_size_pre)) (PreH2 : (x_size_pre < INT_MAX)) (PreH3 : (x_size_pre = (Zlength (input_l)))) (PreH4 : (problem_104_pre input_l )) ,
  (IntArray.full x_pre x_size_pre input_l )
|--
  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
.

Definition p104_unique_digits_partial_solve_wit_2_pure := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= x_size_pre)) (PreH3 : (x_size_pre < INT_MAX)) (PreH4 : (x_size_pre = (Zlength (input_l)))) (PreH5 : (problem_104_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  (IntArray.full x_pre x_size_pre input_l )
|--
  “ (x_size_pre >= 0) ” 
  &&  “ (x_size_pre < INT_MAX) ”
.

Definition p104_unique_digits_partial_solve_wit_2_aux := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= x_size_pre)) (PreH3 : (x_size_pre < INT_MAX)) (PreH4 : (x_size_pre = (Zlength (input_l)))) (PreH5 : (problem_104_pre input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full x_pre x_size_pre input_l )
|--
  “ (x_size_pre >= 0) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full x_pre x_size_pre input_l )
.

Definition p104_unique_digits_partial_solve_wit_2 := p104_unique_digits_partial_solve_wit_2_pure -> p104_unique_digits_partial_solve_wit_2_aux.

Definition p104_unique_digits_partial_solve_wit_3 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < x_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= x_size_pre)) (PreH5 : (x_size_pre < INT_MAX)) (PreH6 : (x_size_pre = (Zlength (input_l)))) (PreH7 : (problem_104_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= x_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_digits_prefix input_l i output_l )) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ”
  &&  (((x_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i x_pre i 0 x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
.

Definition p104_unique_digits_partial_solve_wit_4_pure := 
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < x_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= x_size_pre)) (PreH5 : (x_size_pre < INT_MAX)) (PreH6 : (x_size_pre = (Zlength (input_l)))) (PreH7 : (problem_104_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= x_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_digits_prefix input_l i output_l )) ,
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (0 < (Znth i input_l 0)) ”
) \/
(
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (output_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (x_size_pre <= INT_MAX)) (PreH5 : ((Znth i input_l 0) <= INT_MAX)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (output_size >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (x_size_pre >= INT_MIN)) (PreH10 : ((Znth i input_l 0) >= INT_MIN)) (PreH11 : (i < x_size_pre)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= x_size_pre)) (PreH15 : (x_size_pre < INT_MAX)) (PreH16 : (x_size_pre = (Zlength (input_l)))) (PreH17 : (problem_104_pre input_l )) (PreH18 : (0 <= i)) (PreH19 : (i <= x_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (unique_digits_prefix input_l i output_l )) ,
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (0 < (Znth i input_l 0)) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ”
).

Definition p104_unique_digits_partial_solve_wit_4_pure_split_goal_1 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (output_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (x_size_pre <= INT_MAX)) (PreH5 : ((Znth i input_l 0) <= INT_MAX)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (output_size >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (x_size_pre >= INT_MIN)) (PreH10 : ((Znth i input_l 0) >= INT_MIN)) (PreH11 : (i < x_size_pre)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= x_size_pre)) (PreH15 : (x_size_pre < INT_MAX)) (PreH16 : (x_size_pre = (Zlength (input_l)))) (PreH17 : (problem_104_pre input_l )) (PreH18 : (0 <= i)) (PreH19 : (i <= x_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (unique_digits_prefix input_l i output_l )) ,
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (0 < (Znth i input_l 0)) ”
.

Definition p104_unique_digits_partial_solve_wit_4_pure_split_goal_2 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (output_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (x_size_pre <= INT_MAX)) (PreH5 : ((Znth i input_l 0) <= INT_MAX)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (output_size >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (x_size_pre >= INT_MIN)) (PreH10 : ((Znth i input_l 0) >= INT_MIN)) (PreH11 : (i < x_size_pre)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= x_size_pre)) (PreH15 : (x_size_pre < INT_MAX)) (PreH16 : (x_size_pre = (Zlength (input_l)))) (PreH17 : (problem_104_pre input_l )) (PreH18 : (0 <= i)) (PreH19 : (i <= x_size_pre)) (PreH20 : (0 <= output_size)) (PreH21 : (output_size <= i)) (PreH22 : (output_size = (Zlength (output_l)))) (PreH23 : (unique_digits_prefix input_l i output_l )) ,
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ ((Znth i input_l 0) < INT_MAX) ”
.

Definition p104_unique_digits_partial_solve_wit_4_aux := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (i < x_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= x_size_pre)) (PreH5 : (x_size_pre < INT_MAX)) (PreH6 : (x_size_pre = (Zlength (input_l)))) (PreH7 : (problem_104_pre input_l )) (PreH8 : (0 <= i)) (PreH9 : (i <= x_size_pre)) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= i)) (PreH12 : (output_size = (Zlength (output_l)))) (PreH13 : (unique_digits_prefix input_l i output_l )) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (0 < (Znth i input_l 0)) ” 
  &&  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ”
  &&  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
.

Definition p104_unique_digits_partial_solve_wit_4 := p104_unique_digits_partial_solve_wit_4_pure -> p104_unique_digits_partial_solve_wit_4_aux.

Definition p104_unique_digits_partial_solve_wit_5 := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (output_size: Z) (i: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (only_odd_digits (Znth i input_l 0) )) (PreH3 : (i < x_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= x_size_pre)) (PreH7 : (x_size_pre < INT_MAX)) (PreH8 : (x_size_pre = (Zlength (input_l)))) (PreH9 : (problem_104_pre input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= x_size_pre)) (PreH12 : (0 <= output_size)) (PreH13 : (output_size <= i)) (PreH14 : (output_size = (Zlength (output_l)))) (PreH15 : (unique_digits_prefix input_l i output_l )) (PreH16 : (retval <> 0)) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (retval <> 0) ” 
  &&  “ (only_odd_digits (Znth i input_l 0) ) ” 
  &&  “ (i < x_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_size_pre) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l i output_l ) ” 
  &&  “ (retval <> 0) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) x_size_pre )
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
.

Definition p104_unique_digits_partial_solve_wit_6_pure := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= x_size_pre)) (PreH9 : (output_size = (Zlength (output_l)))) (PreH10 : (unique_digits_prefix input_l x_size_pre output_l )) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "x_size" ) )) # Int  |-> x_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((( &( "i" ) )) # Int  |-> x_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= x_size_pre) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ”
.

Definition p104_unique_digits_partial_solve_wit_6_aux := 
forall (x_size_pre: Z) (x_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (out: Z) (data: Z) (output_size: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= x_size_pre)) (PreH4 : (x_size_pre < INT_MAX)) (PreH5 : (x_size_pre = (Zlength (input_l)))) (PreH6 : (problem_104_pre input_l )) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= x_size_pre)) (PreH9 : (output_size = (Zlength (output_l)))) (PreH10 : (unique_digits_prefix input_l x_size_pre output_l )) ,
  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
|--
  “ (data <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= x_size_pre) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= x_size_pre) ” 
  &&  “ (x_size_pre < INT_MAX) ” 
  &&  “ (x_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_104_pre input_l ) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= x_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (unique_digits_prefix input_l x_size_pre output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size x_size_pre )
  **  (IntArray.full x_pre x_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p104_unique_digits_partial_solve_wit_6 := p104_unique_digits_partial_solve_wit_6_pure -> p104_unique_digits_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_has_only_odd_digits_int_safety_wit_1 : has_only_odd_digits_int_safety_wit_1.
Axiom proof_of_has_only_odd_digits_int_safety_wit_2 : has_only_odd_digits_int_safety_wit_2.
Axiom proof_of_has_only_odd_digits_int_safety_wit_3 : has_only_odd_digits_int_safety_wit_3.
Axiom proof_of_has_only_odd_digits_int_safety_wit_4 : has_only_odd_digits_int_safety_wit_4.
Axiom proof_of_has_only_odd_digits_int_safety_wit_5 : has_only_odd_digits_int_safety_wit_5.
Axiom proof_of_has_only_odd_digits_int_safety_wit_6 : has_only_odd_digits_int_safety_wit_6.
Axiom proof_of_has_only_odd_digits_int_safety_wit_7 : has_only_odd_digits_int_safety_wit_7.
Axiom proof_of_has_only_odd_digits_int_safety_wit_8 : has_only_odd_digits_int_safety_wit_8.
Axiom proof_of_has_only_odd_digits_int_safety_wit_9 : has_only_odd_digits_int_safety_wit_9.
Axiom proof_of_has_only_odd_digits_int_safety_wit_10 : has_only_odd_digits_int_safety_wit_10.
Axiom proof_of_has_only_odd_digits_int_safety_wit_11 : has_only_odd_digits_int_safety_wit_11.
Axiom proof_of_has_only_odd_digits_int_safety_wit_12 : has_only_odd_digits_int_safety_wit_12.
Axiom proof_of_has_only_odd_digits_int_safety_wit_13 : has_only_odd_digits_int_safety_wit_13.
Axiom proof_of_has_only_odd_digits_int_safety_wit_14 : has_only_odd_digits_int_safety_wit_14.
Axiom proof_of_has_only_odd_digits_int_safety_wit_15 : has_only_odd_digits_int_safety_wit_15.
Axiom proof_of_has_only_odd_digits_int_entail_wit_1 : has_only_odd_digits_int_entail_wit_1.
Axiom proof_of_has_only_odd_digits_int_entail_wit_2_1 : has_only_odd_digits_int_entail_wit_2_1.
Axiom proof_of_has_only_odd_digits_int_entail_wit_2_2 : has_only_odd_digits_int_entail_wit_2_2.
Axiom proof_of_has_only_odd_digits_int_entail_wit_2_3 : has_only_odd_digits_int_entail_wit_2_3.
Axiom proof_of_has_only_odd_digits_int_entail_wit_2_4 : has_only_odd_digits_int_entail_wit_2_4.
Axiom proof_of_has_only_odd_digits_int_entail_wit_3_1 : has_only_odd_digits_int_entail_wit_3_1.
Axiom proof_of_has_only_odd_digits_int_entail_wit_3_2 : has_only_odd_digits_int_entail_wit_3_2.
Axiom proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Axiom proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Axiom proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Axiom proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Axiom proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Axiom proof_of_p104_unique_digits_safety_wit_1 : p104_unique_digits_safety_wit_1.
Axiom proof_of_p104_unique_digits_safety_wit_2 : p104_unique_digits_safety_wit_2.
Axiom proof_of_p104_unique_digits_safety_wit_3 : p104_unique_digits_safety_wit_3.
Axiom proof_of_p104_unique_digits_safety_wit_4 : p104_unique_digits_safety_wit_4.
Axiom proof_of_p104_unique_digits_safety_wit_5 : p104_unique_digits_safety_wit_5.
Axiom proof_of_p104_unique_digits_safety_wit_6 : p104_unique_digits_safety_wit_6.
Axiom proof_of_p104_unique_digits_safety_wit_7 : p104_unique_digits_safety_wit_7.
Axiom proof_of_p104_unique_digits_safety_wit_8 : p104_unique_digits_safety_wit_8.
Axiom proof_of_p104_unique_digits_safety_wit_9 : p104_unique_digits_safety_wit_9.
Axiom proof_of_p104_unique_digits_safety_wit_10 : p104_unique_digits_safety_wit_10.
Axiom proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Axiom proof_of_p104_unique_digits_entail_wit_2_1 : p104_unique_digits_entail_wit_2_1.
Axiom proof_of_p104_unique_digits_entail_wit_2_2 : p104_unique_digits_entail_wit_2_2.
Axiom proof_of_p104_unique_digits_entail_wit_3_1 : p104_unique_digits_entail_wit_3_1.
Axiom proof_of_p104_unique_digits_entail_wit_3_2 : p104_unique_digits_entail_wit_3_2.
Axiom proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Axiom proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Axiom proof_of_p104_unique_digits_entail_wit_5 : p104_unique_digits_entail_wit_5.
Axiom proof_of_p104_unique_digits_entail_wit_6 : p104_unique_digits_entail_wit_6.
Axiom proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Axiom proof_of_p104_unique_digits_partial_solve_wit_1 : p104_unique_digits_partial_solve_wit_1.
Axiom proof_of_p104_unique_digits_partial_solve_wit_2_pure : p104_unique_digits_partial_solve_wit_2_pure.
Axiom proof_of_p104_unique_digits_partial_solve_wit_2 : p104_unique_digits_partial_solve_wit_2.
Axiom proof_of_p104_unique_digits_partial_solve_wit_3 : p104_unique_digits_partial_solve_wit_3.
Axiom proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Axiom proof_of_p104_unique_digits_partial_solve_wit_4 : p104_unique_digits_partial_solve_wit_4.
Axiom proof_of_p104_unique_digits_partial_solve_wit_5 : p104_unique_digits_partial_solve_wit_5.
Axiom proof_of_p104_unique_digits_partial_solve_wit_6_pure : p104_unique_digits_partial_solve_wit_6_pure.
Axiom proof_of_p104_unique_digits_partial_solve_wit_6 : p104_unique_digits_partial_solve_wit_6.

End VC_Correct.
