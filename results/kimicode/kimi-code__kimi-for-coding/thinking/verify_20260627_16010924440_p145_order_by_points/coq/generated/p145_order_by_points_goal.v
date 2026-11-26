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
Require Import p145_order_by_points.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function abs -----*)

Definition abs_safety_wit_1 := 
forall (x_pre: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 := 
forall (x_pre: Z) ,
  “ (x_pre < 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (x_pre <> (INT_MIN)) ”
.

Definition abs_return_wit_1 := 
forall (x_pre: Z) ,
  “ (x_pre >= 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  emp
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
.

Definition abs_return_wit_2 := 
forall (x_pre: Z) ,
  “ (x_pre < 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  emp
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
.

(*----- Function signed_digit_score -----*)

Definition signed_digit_score_safety_wit_1 := 
forall (x_pre: Z) (retval: Z) ,
  “ (retval = (Zabs (x_pre))) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ”
  &&  ((( &( "msd" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_2 := 
forall (x_pre: Z) (retval: Z) ,
  “ (retval = (Zabs (x_pre))) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "msd" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_3 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_4 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition signed_digit_score_safety_wit_5 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_6 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((sum + (-t) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (-t) )) ”
.

Definition signed_digit_score_safety_wit_7 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x >= 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((sum + t ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + t )) ”
.

Definition signed_digit_score_safety_wit_8 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_9 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (t <> (INT_MIN)) ”
.

Definition signed_digit_score_safety_wit_10 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ (sum = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_11 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ (sum = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_12 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ (sum = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition signed_digit_score_safety_wit_13 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ (sum = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition signed_digit_score_safety_wit_14 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((p * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * 10 )) ”
.

Definition signed_digit_score_safety_wit_15 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_16 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ ((p * 10 ) <= t) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((p * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * 10 )) ”
.

Definition signed_digit_score_safety_wit_17 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ ((p * 10 ) <= t) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_18 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ ((p * 10 ) > t) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (p <> (-1))) ” 
  &&  “ (p <> 0) ”
.

Definition signed_digit_score_safety_wit_19 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ (sum = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_20 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ (sum = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_21 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_22 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t > 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((sum + (t % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (t % ( 10 ) ) )) ”
.

Definition signed_digit_score_safety_wit_23 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t > 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition signed_digit_score_safety_wit_24 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t > 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_25 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t > 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (t % ( 10 ) ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition signed_digit_score_safety_wit_26 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t > 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "msd" ) )) # Int  |-> msd)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (t % ( 10 ) ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_entail_wit_1 := 
forall (x_pre: Z) (retval: Z) ,
  “ (retval = (Zabs (x_pre))) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ”
  &&  emp
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x_pre)) retval ) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_2 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
|--
  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) (t ÷ 10 ) ) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_3_1 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) (retval: Z) ,
  “ (retval = (Zabs (x))) ” 
  &&  “ (x < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
|--
  (“ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (t = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ ((sum + (-t) ) = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (retval = (Zabs (x))) ”
  &&  emp)
  ||
  (“ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (t = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ ((sum + (-t) ) = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (retval = (Zabs (x))) ”
  &&  emp)
.

Definition signed_digit_score_entail_wit_3_2 := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) (retval: Z) ,
  “ (retval = (Zabs (x))) ” 
  &&  “ (x >= 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
|--
  (“ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (t = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ ((sum + t ) = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (retval = (Zabs (x))) ”
  &&  emp)
  ||
  (“ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (t = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ ((sum + t ) = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (retval = (Zabs (x))) ”
  &&  emp)
.

Definition signed_digit_score_entail_wit_4_1 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ (sum = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  emp
|--
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t 1 sum ) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_4_2 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t >= 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ (sum = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  emp
|--
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t 1 sum ) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_5 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ ((p * 10 ) <= t) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  emp
|--
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t (p * 10 ) sum ) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_6_1 := 
forall (t: Z) (p: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ ((p * 10 ) > t) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (highest_power10_state x t p sum ) ”
  &&  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> (t % ( p ) ))
|--
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_6_2 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x >= 0) ” 
  &&  “ (sum = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> 0)
|--
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_6_3 := 
forall (x: Z) (msd: Z) (sum: Z) (t: Z) ,
  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ” 
  &&  “ (x < 0) ” 
  &&  “ (sum = (-(first_digit_value_145 ((Zabs (x)))))) ” 
  &&  “ (t = (Zabs (x))) ”
  &&  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> 0)
|--
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ”
  &&  emp
.

Definition signed_digit_score_entail_wit_7 := 
forall (x_pre: Z) (x: Z) (msd: Z) ,
  “ (INT_MIN < x) ” 
  &&  “ (x < INT_MAX) ” 
  &&  “ ((Zabs (x)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x))))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
|--
  EX (t: Z)  (sum: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
.

Definition signed_digit_score_entail_wit_8 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t > 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  emp
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre (t ÷ 10 ) (sum + (t % ( 10 ) ) ) ) ”
  &&  emp
.

Definition signed_digit_score_return_wit_1 := 
forall (x_pre: Z) (t: Z) (sum: Z) (msd: Z) ,
  “ (t <= 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (msd = (first_digit_value_145 ((Zabs (x_pre))))) ” 
  &&  “ (signed_digit_tail_state x_pre t sum ) ”
  &&  emp
|--
  “ (signed_digit_score_result x_pre sum ) ”
  &&  emp
.

Definition signed_digit_score_partial_solve_wit_1_pure := 
forall (x_pre: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ”
  &&  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
.

Definition signed_digit_score_partial_solve_wit_1_aux := 
forall (x_pre: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ”
  &&  emp
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ”
  &&  emp
.

Definition signed_digit_score_partial_solve_wit_1 := signed_digit_score_partial_solve_wit_1_pure -> signed_digit_score_partial_solve_wit_1_aux.

Definition signed_digit_score_partial_solve_wit_2_pure := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-t) ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (INT_MIN < x) ” 
  &&  “ (x <= INT_MAX) ”
.

Definition signed_digit_score_partial_solve_wit_2_aux := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
|--
  “ (INT_MIN < x) ” 
  &&  “ (x <= INT_MAX) ” 
  &&  “ (x < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
.

Definition signed_digit_score_partial_solve_wit_2 := signed_digit_score_partial_solve_wit_2_pure -> signed_digit_score_partial_solve_wit_2_aux.

Definition signed_digit_score_partial_solve_wit_3_pure := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x >= 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "msd" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> (sum + t ))
  **  ((( &( "t" ) )) # Int  |-> t)
|--
  “ (INT_MIN < x) ” 
  &&  “ (x <= INT_MAX) ”
.

Definition signed_digit_score_partial_solve_wit_3_aux := 
forall (t: Z) (sum: Z) (msd: Z) (x: Z) ,
  “ (x >= 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
|--
  “ (INT_MIN < x) ” 
  &&  “ (x <= INT_MAX) ” 
  &&  “ (x >= 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x) ” 
  &&  “ (msd = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x)) t ) ”
  &&  emp
.

Definition signed_digit_score_partial_solve_wit_3 := signed_digit_score_partial_solve_wit_3_pure -> signed_digit_score_partial_solve_wit_3_aux.

(*----- Function p145_order_by_points -----*)

Definition p145_order_by_points_safety_wit_1 := 
forall (input_l: (@list Z)) (data: Z) (score: Z) (out: Z) (out_size: Z) (nums_size: Z) (out_data: Z) (nums: Z) ,
  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_size = nums_size) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full data nums_size )
  **  (IntArray.undef_full score nums_size )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  (IntArray.full nums nums_size input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_2 := 
forall (input_l: (@list Z)) (data: Z) (score: Z) (out: Z) (out_size: Z) (nums_size: Z) (out_data: Z) (nums: Z) ,
  “ (data = 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_size = nums_size) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full data nums_size )
  **  (IntArray.undef_full score nums_size )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  (IntArray.full nums nums_size input_l )
|--
  “ False ”
.

Definition p145_order_by_points_safety_wit_3 := 
forall (input_l: (@list Z)) (data: Z) (score: Z) (out: Z) (out_size: Z) (nums_size: Z) (out_data: Z) (nums: Z) ,
  “ (data <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_size = nums_size) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full data nums_size )
  **  (IntArray.undef_full score nums_size )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  (IntArray.full nums nums_size input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_4 := 
forall (input_l: (@list Z)) (data: Z) (score: Z) (out: Z) (out_size: Z) (nums_size: Z) (out_data: Z) (nums: Z) ,
  “ (score = 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_size = nums_size) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full data nums_size )
  **  (IntArray.undef_full score nums_size )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  (IntArray.full nums nums_size input_l )
|--
  “ False ”
.

Definition p145_order_by_points_safety_wit_5 := 
forall (input_l: (@list Z)) (data: Z) (score: Z) (out: Z) (out_size: Z) (nums_size: Z) (out_data: Z) (nums: Z) ,
  “ (score <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_size = nums_size) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full data nums_size )
  **  (IntArray.undef_full score nums_size )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  (IntArray.full nums nums_size input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) (retval: Z) ,
  “ (signed_digit_score_result (Znth i input_l 0) retval ) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.seg score 0 (i + 1 ) (app (scores_l) ((cons (retval) (nil)))) )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p145_order_by_points_safety_wit_7 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state i input_l output_l scores_l ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_9 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_10 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_11 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth j scores_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_12 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth j scores_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_13 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j scores_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_14 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j scores_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_15 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_16 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_17 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_18 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_19 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ (j >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p145_order_by_points_safety_wit_20 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) <= (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p145_order_by_points_safety_wit_21 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre (replace_Znth ((j - 1 )) ((Znth j output_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)))) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p145_order_by_points_entail_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  EX (out_data: Z)  (out_size: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (out_size = nums_size_pre) ” 
  &&  “ (retval_2 = out_data) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_entail_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (data: Z) (score: Z) (out: Z) (out_size: Z) (nums_size: Z) (out_data: Z) (nums: Z) ,
  “ (score <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (out_size = nums_size) ” 
  &&  “ (data = out_data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.undef_full data nums_size )
  **  (IntArray.undef_full score nums_size )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  (IntArray.full nums nums_size input_l )
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix 0 input_l output_l scores_l ) ”
  &&  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.seg data 0 0 output_l )
  **  (IntArray.undef_seg data 0 nums_size_pre )
  **  (IntArray.seg score 0 0 scores_l )
  **  (IntArray.undef_seg score 0 nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_entail_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l_2: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) (retval: Z) ,
  “ (signed_digit_score_result (Znth i input_l 0) retval ) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l_2 scores_l_2 ) ”
  &&  (IntArray.seg score 0 (i + 1 ) (app (scores_l_2) ((cons (retval) (nil)))) )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix (i + 1 ) input_l output_l scores_l ) ”
  &&  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 (i + 1 ) scores_l )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_entail_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l_2: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l_2 scores_l_2 ) ”
  &&  (IntArray.seg data 0 i output_l_2 )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i scores_l_2 )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state 0 input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_entail_wit_5 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l_2: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state i input_l output_l_2 scores_l_2 ) ”
  &&  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full score nums_size_pre scores_l_2 )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i 1 input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_entail_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l_2: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ (j >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l_2 scores_l_2 ) ”
  &&  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full score nums_size_pre scores_l_2 )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state (i + 1 ) input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_entail_wit_7_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l_2: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l_2 0) > (Znth j scores_l_2 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l_2 scores_l_2 ) ”
  &&  (IntArray.full data nums_size_pre (replace_Znth ((j - 1 )) ((Znth j output_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l_2 0)) (output_l_2)))) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l_2 0)) (scores_l_2)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i (j + 1 ) input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_entail_wit_7_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l_2: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l_2 0) <= (Znth j scores_l_2 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l_2 scores_l_2 ) ”
  &&  (IntArray.full score nums_size_pre scores_l_2 )
  **  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (scores_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i (j + 1 ) input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_return_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data_2: Z) (i: Z) ,
  “ (i >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state i input_l output_l_2 scores_l ) ”
  &&  (IntArray.full data_2 nums_size_pre output_l_2 )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (output_l: (@list Z))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (problem_145_spec input_l output_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_2_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  ((( &( "score" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (nums_size_pre >= 0) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_2_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (nums_size_pre >= 0) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_2 := p145_order_by_points_partial_solve_wit_2_pure -> p145_order_by_points_partial_solve_wit_2_aux.

Definition p145_order_by_points_partial_solve_wit_3_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (nums_size_pre >= 0) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_3_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (nums_size_pre >= 0) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_3 := p145_order_by_points_partial_solve_wit_3_pure -> p145_order_by_points_partial_solve_wit_3_aux.

Definition p145_order_by_points_partial_solve_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (((nums_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_5 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (((nums_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_7_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Zabs ((Znth i input_l 0))) < 100000000) ” 
  &&  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p145_order_by_points_partial_solve_wit_7_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Zabs ((Znth i input_l 0))) < 100000000) ” 
  &&  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_7 := p145_order_by_points_partial_solve_wit_7_pure -> p145_order_by_points_partial_solve_wit_7_aux.

Definition p145_order_by_points_partial_solve_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) (retval: Z) ,
  “ (signed_digit_score_result (Znth i input_l 0) retval ) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  (IntArray.undef_seg score i nums_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (signed_digit_score_result (Znth i input_l 0) retval ) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_copy_prefix i input_l output_l scores_l ) ”
  &&  (((score + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 i scores_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_9 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((score + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) scores_l 0))
  **  (IntArray.missing_i score (j - 1 ) 0 nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_10 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((score + (j * sizeof(INT) ) )) # Int  |-> (Znth j scores_l 0))
  **  (IntArray.missing_i score j 0 nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_11 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((score + (j * sizeof(INT) ) )) # Int  |-> (Znth j scores_l 0))
  **  (IntArray.missing_i score j 0 nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_12 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((score + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) scores_l 0))
  **  (IntArray.missing_i score (j - 1 ) 0 nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_13 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((score + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i score j 0 nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_14 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)) )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((score + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i score (j - 1 ) 0 nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)) )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_15 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth j output_l 0))
  **  (IntArray.missing_i data j 0 nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_16 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) output_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_17 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data j 0 nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_18 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (j: Z) (i: Z) ,
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ ((Znth (j - 1 ) scores_l 0) > (Znth j scores_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_inner_state i j input_l output_l scores_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j scores_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) scores_l 0)) (scores_l)))) )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_19_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state i input_l output_l scores_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (scores_l))) ”
.

Definition p145_order_by_points_partial_solve_wit_19_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (scores_l: (@list Z)) (out: Z) (score: Z) (data: Z) (i: Z) ,
  “ (i >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state i input_l output_l scores_l ) ”
  &&  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (scores_l))) ” 
  &&  “ (i >= nums_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (order_sort_outer_state i input_l output_l scores_l ) ”
  &&  (IntArray.full score nums_size_pre scores_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
.

Definition p145_order_by_points_partial_solve_wit_19 := p145_order_by_points_partial_solve_wit_19_pure -> p145_order_by_points_partial_solve_wit_19_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_signed_digit_score_safety_wit_1 : signed_digit_score_safety_wit_1.
Axiom proof_of_signed_digit_score_safety_wit_2 : signed_digit_score_safety_wit_2.
Axiom proof_of_signed_digit_score_safety_wit_3 : signed_digit_score_safety_wit_3.
Axiom proof_of_signed_digit_score_safety_wit_4 : signed_digit_score_safety_wit_4.
Axiom proof_of_signed_digit_score_safety_wit_5 : signed_digit_score_safety_wit_5.
Axiom proof_of_signed_digit_score_safety_wit_6 : signed_digit_score_safety_wit_6.
Axiom proof_of_signed_digit_score_safety_wit_7 : signed_digit_score_safety_wit_7.
Axiom proof_of_signed_digit_score_safety_wit_8 : signed_digit_score_safety_wit_8.
Axiom proof_of_signed_digit_score_safety_wit_9 : signed_digit_score_safety_wit_9.
Axiom proof_of_signed_digit_score_safety_wit_10 : signed_digit_score_safety_wit_10.
Axiom proof_of_signed_digit_score_safety_wit_11 : signed_digit_score_safety_wit_11.
Axiom proof_of_signed_digit_score_safety_wit_12 : signed_digit_score_safety_wit_12.
Axiom proof_of_signed_digit_score_safety_wit_13 : signed_digit_score_safety_wit_13.
Axiom proof_of_signed_digit_score_safety_wit_14 : signed_digit_score_safety_wit_14.
Axiom proof_of_signed_digit_score_safety_wit_15 : signed_digit_score_safety_wit_15.
Axiom proof_of_signed_digit_score_safety_wit_16 : signed_digit_score_safety_wit_16.
Axiom proof_of_signed_digit_score_safety_wit_17 : signed_digit_score_safety_wit_17.
Axiom proof_of_signed_digit_score_safety_wit_18 : signed_digit_score_safety_wit_18.
Axiom proof_of_signed_digit_score_safety_wit_19 : signed_digit_score_safety_wit_19.
Axiom proof_of_signed_digit_score_safety_wit_20 : signed_digit_score_safety_wit_20.
Axiom proof_of_signed_digit_score_safety_wit_21 : signed_digit_score_safety_wit_21.
Axiom proof_of_signed_digit_score_safety_wit_22 : signed_digit_score_safety_wit_22.
Axiom proof_of_signed_digit_score_safety_wit_23 : signed_digit_score_safety_wit_23.
Axiom proof_of_signed_digit_score_safety_wit_24 : signed_digit_score_safety_wit_24.
Axiom proof_of_signed_digit_score_safety_wit_25 : signed_digit_score_safety_wit_25.
Axiom proof_of_signed_digit_score_safety_wit_26 : signed_digit_score_safety_wit_26.
Axiom proof_of_signed_digit_score_entail_wit_1 : signed_digit_score_entail_wit_1.
Axiom proof_of_signed_digit_score_entail_wit_2 : signed_digit_score_entail_wit_2.
Axiom proof_of_signed_digit_score_entail_wit_3_1 : signed_digit_score_entail_wit_3_1.
Axiom proof_of_signed_digit_score_entail_wit_3_2 : signed_digit_score_entail_wit_3_2.
Axiom proof_of_signed_digit_score_entail_wit_4_1 : signed_digit_score_entail_wit_4_1.
Axiom proof_of_signed_digit_score_entail_wit_4_2 : signed_digit_score_entail_wit_4_2.
Axiom proof_of_signed_digit_score_entail_wit_5 : signed_digit_score_entail_wit_5.
Axiom proof_of_signed_digit_score_entail_wit_6_1 : signed_digit_score_entail_wit_6_1.
Axiom proof_of_signed_digit_score_entail_wit_6_2 : signed_digit_score_entail_wit_6_2.
Axiom proof_of_signed_digit_score_entail_wit_6_3 : signed_digit_score_entail_wit_6_3.
Axiom proof_of_signed_digit_score_entail_wit_7 : signed_digit_score_entail_wit_7.
Axiom proof_of_signed_digit_score_entail_wit_8 : signed_digit_score_entail_wit_8.
Axiom proof_of_signed_digit_score_return_wit_1 : signed_digit_score_return_wit_1.
Axiom proof_of_signed_digit_score_partial_solve_wit_1_pure : signed_digit_score_partial_solve_wit_1_pure.
Axiom proof_of_signed_digit_score_partial_solve_wit_1 : signed_digit_score_partial_solve_wit_1.
Axiom proof_of_signed_digit_score_partial_solve_wit_2_pure : signed_digit_score_partial_solve_wit_2_pure.
Axiom proof_of_signed_digit_score_partial_solve_wit_2 : signed_digit_score_partial_solve_wit_2.
Axiom proof_of_signed_digit_score_partial_solve_wit_3_pure : signed_digit_score_partial_solve_wit_3_pure.
Axiom proof_of_signed_digit_score_partial_solve_wit_3 : signed_digit_score_partial_solve_wit_3.
Axiom proof_of_p145_order_by_points_safety_wit_1 : p145_order_by_points_safety_wit_1.
Axiom proof_of_p145_order_by_points_safety_wit_2 : p145_order_by_points_safety_wit_2.
Axiom proof_of_p145_order_by_points_safety_wit_3 : p145_order_by_points_safety_wit_3.
Axiom proof_of_p145_order_by_points_safety_wit_4 : p145_order_by_points_safety_wit_4.
Axiom proof_of_p145_order_by_points_safety_wit_5 : p145_order_by_points_safety_wit_5.
Axiom proof_of_p145_order_by_points_safety_wit_6 : p145_order_by_points_safety_wit_6.
Axiom proof_of_p145_order_by_points_safety_wit_7 : p145_order_by_points_safety_wit_7.
Axiom proof_of_p145_order_by_points_safety_wit_8 : p145_order_by_points_safety_wit_8.
Axiom proof_of_p145_order_by_points_safety_wit_9 : p145_order_by_points_safety_wit_9.
Axiom proof_of_p145_order_by_points_safety_wit_10 : p145_order_by_points_safety_wit_10.
Axiom proof_of_p145_order_by_points_safety_wit_11 : p145_order_by_points_safety_wit_11.
Axiom proof_of_p145_order_by_points_safety_wit_12 : p145_order_by_points_safety_wit_12.
Axiom proof_of_p145_order_by_points_safety_wit_13 : p145_order_by_points_safety_wit_13.
Axiom proof_of_p145_order_by_points_safety_wit_14 : p145_order_by_points_safety_wit_14.
Axiom proof_of_p145_order_by_points_safety_wit_15 : p145_order_by_points_safety_wit_15.
Axiom proof_of_p145_order_by_points_safety_wit_16 : p145_order_by_points_safety_wit_16.
Axiom proof_of_p145_order_by_points_safety_wit_17 : p145_order_by_points_safety_wit_17.
Axiom proof_of_p145_order_by_points_safety_wit_18 : p145_order_by_points_safety_wit_18.
Axiom proof_of_p145_order_by_points_safety_wit_19 : p145_order_by_points_safety_wit_19.
Axiom proof_of_p145_order_by_points_safety_wit_20 : p145_order_by_points_safety_wit_20.
Axiom proof_of_p145_order_by_points_safety_wit_21 : p145_order_by_points_safety_wit_21.
Axiom proof_of_p145_order_by_points_entail_wit_1 : p145_order_by_points_entail_wit_1.
Axiom proof_of_p145_order_by_points_entail_wit_2 : p145_order_by_points_entail_wit_2.
Axiom proof_of_p145_order_by_points_entail_wit_3 : p145_order_by_points_entail_wit_3.
Axiom proof_of_p145_order_by_points_entail_wit_4 : p145_order_by_points_entail_wit_4.
Axiom proof_of_p145_order_by_points_entail_wit_5 : p145_order_by_points_entail_wit_5.
Axiom proof_of_p145_order_by_points_entail_wit_6 : p145_order_by_points_entail_wit_6.
Axiom proof_of_p145_order_by_points_entail_wit_7_1 : p145_order_by_points_entail_wit_7_1.
Axiom proof_of_p145_order_by_points_entail_wit_7_2 : p145_order_by_points_entail_wit_7_2.
Axiom proof_of_p145_order_by_points_return_wit_1 : p145_order_by_points_return_wit_1.
Axiom proof_of_p145_order_by_points_partial_solve_wit_1 : p145_order_by_points_partial_solve_wit_1.
Axiom proof_of_p145_order_by_points_partial_solve_wit_2_pure : p145_order_by_points_partial_solve_wit_2_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_2 : p145_order_by_points_partial_solve_wit_2.
Axiom proof_of_p145_order_by_points_partial_solve_wit_3_pure : p145_order_by_points_partial_solve_wit_3_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_3 : p145_order_by_points_partial_solve_wit_3.
Axiom proof_of_p145_order_by_points_partial_solve_wit_4 : p145_order_by_points_partial_solve_wit_4.
Axiom proof_of_p145_order_by_points_partial_solve_wit_5 : p145_order_by_points_partial_solve_wit_5.
Axiom proof_of_p145_order_by_points_partial_solve_wit_6 : p145_order_by_points_partial_solve_wit_6.
Axiom proof_of_p145_order_by_points_partial_solve_wit_7_pure : p145_order_by_points_partial_solve_wit_7_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_7 : p145_order_by_points_partial_solve_wit_7.
Axiom proof_of_p145_order_by_points_partial_solve_wit_8 : p145_order_by_points_partial_solve_wit_8.
Axiom proof_of_p145_order_by_points_partial_solve_wit_9 : p145_order_by_points_partial_solve_wit_9.
Axiom proof_of_p145_order_by_points_partial_solve_wit_10 : p145_order_by_points_partial_solve_wit_10.
Axiom proof_of_p145_order_by_points_partial_solve_wit_11 : p145_order_by_points_partial_solve_wit_11.
Axiom proof_of_p145_order_by_points_partial_solve_wit_12 : p145_order_by_points_partial_solve_wit_12.
Axiom proof_of_p145_order_by_points_partial_solve_wit_13 : p145_order_by_points_partial_solve_wit_13.
Axiom proof_of_p145_order_by_points_partial_solve_wit_14 : p145_order_by_points_partial_solve_wit_14.
Axiom proof_of_p145_order_by_points_partial_solve_wit_15 : p145_order_by_points_partial_solve_wit_15.
Axiom proof_of_p145_order_by_points_partial_solve_wit_16 : p145_order_by_points_partial_solve_wit_16.
Axiom proof_of_p145_order_by_points_partial_solve_wit_17 : p145_order_by_points_partial_solve_wit_17.
Axiom proof_of_p145_order_by_points_partial_solve_wit_18 : p145_order_by_points_partial_solve_wit_18.
Axiom proof_of_p145_order_by_points_partial_solve_wit_19_pure : p145_order_by_points_partial_solve_wit_19_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_19 : p145_order_by_points_partial_solve_wit_19.

End VC_Correct.
