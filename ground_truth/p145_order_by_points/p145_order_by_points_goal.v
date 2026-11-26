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
forall (x_pre: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 := 
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (x_pre <> (INT_MIN)) ”
.

Definition abs_return_wit_1 := 
(
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
) \/
(
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 := 
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  (x_pre = (Zabs (x_pre)))
.

Definition abs_return_wit_2 := 
(
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
) \/
(
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 := 
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  ((-x_pre) = (Zabs (x_pre)))
.

(*----- Function signed_digit_score -----*)

Definition signed_digit_score_safety_wit_1 := 
forall (x_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) ,
  ((( &( "msd" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_2 := 
forall (x_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) ,
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "msd" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_3 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : ((Zabs (x_pre)) < 100000000)) (PreH4 : (0 <= t)) (PreH5 : (t < 100000000)) (PreH6 : (sum = 0)) (PreH7 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_4 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition signed_digit_score_safety_wit_5 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_6 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre < 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ ((sum + (-t) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (-t) )) ”
.

Definition signed_digit_score_safety_wit_7 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ ((sum + t ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + t )) ”
.

Definition signed_digit_score_safety_wit_8 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t < 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_9 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre < 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (t <> (INT_MIN)) ”
.

Definition signed_digit_score_safety_wit_10 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (x_pre >= 0)) (PreH3 : (t < 10)) (PreH4 : (INT_MIN < x_pre)) (PreH5 : (x_pre < INT_MAX)) (PreH6 : ((Zabs (x_pre)) < 100000000)) (PreH7 : (0 <= t)) (PreH8 : (t < 100000000)) (PreH9 : (sum = 0)) (PreH10 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> (sum + t ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_11 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (x_pre < 0)) (PreH3 : (t < 10)) (PreH4 : (INT_MIN < x_pre)) (PreH5 : (x_pre < INT_MAX)) (PreH6 : ((Zabs (x_pre)) < 100000000)) (PreH7 : (0 <= t)) (PreH8 : (t < 100000000)) (PreH9 : (sum = 0)) (PreH10 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-t) ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_12 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> (sum + t ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition signed_digit_score_safety_wit_13 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-t) ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition signed_digit_score_safety_wit_14 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : ((Zabs (x_pre)) < 100000000)) (PreH4 : (10 <= t)) (PreH5 : (t < 100000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= t)) (PreH8 : ((INT_MIN + 10 ) <= sum)) (PreH9 : (sum <= (INT_MAX - 10 ))) (PreH10 : (highest_power10_state x_pre t p sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((p * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * 10 )) ”
.

Definition signed_digit_score_safety_wit_15 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : ((Zabs (x_pre)) < 100000000)) (PreH4 : (10 <= t)) (PreH5 : (t < 100000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= t)) (PreH8 : ((INT_MIN + 10 ) <= sum)) (PreH9 : (sum <= (INT_MAX - 10 ))) (PreH10 : (highest_power10_state x_pre t p sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_16 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) <= t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((p * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * 10 )) ”
.

Definition signed_digit_score_safety_wit_17 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) <= t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_18 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((t <> (INT_MIN)) \/ (p <> (-1))) ” 
  &&  “ (p <> 0) ”
.

Definition signed_digit_score_safety_wit_19 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> (sum + t ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_20 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-t) ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_21 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : ((Zabs (x_pre)) < 100000000)) (PreH4 : (0 <= t)) (PreH5 : (t < 100000000)) (PreH6 : ((-100) <= sum)) (PreH7 : (sum <= 100)) (PreH8 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition signed_digit_score_safety_wit_22 := 
(
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((sum + (t % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (t % ( 10 ) ) )) ”
) \/
(
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((sum + (t % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (t % ( 10 ) ) )) ”
).

Definition signed_digit_score_safety_wit_22_split_goal_1 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((sum + (t % ( 10 ) ) ) <= INT_MAX) ”
.

Definition signed_digit_score_safety_wit_22_split_goal_2 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((INT_MIN) <= (sum + (t % ( 10 ) ) )) ”
.

Definition signed_digit_score_safety_wit_23 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition signed_digit_score_safety_wit_24 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_safety_wit_25 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (t % ( 10 ) ) ))
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ ((t <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition signed_digit_score_safety_wit_26 := 
forall (x_pre: Z) (msd_addr_v: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (t % ( 10 ) ) ))
  **  ((( &( "msd" ) )) # Int  |-> msd_addr_v)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition signed_digit_score_entail_wit_1 := 
(
forall (x_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 100000000) ” 
  &&  “ (0 = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x_pre)) retval ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) ,
  TT && emp 
|--
  “ (first_digit_state_145 retval retval ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_1_split_goal_1 := 
forall (x_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) ,
  (first_digit_state_145 retval retval )
.

Definition signed_digit_score_entail_wit_1_split_goal_2 := 
forall (x_pre: Z) (retval: Z) (PreH1 : (retval = (Zabs (x_pre)))) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) ,
  (0 <= retval)
.

Definition signed_digit_score_entail_wit_2 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= (t ÷ 10 )) ” 
  &&  “ ((t ÷ 10 ) < 100000000) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x_pre)) (t ÷ 10 ) ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (first_digit_state_145 (Zabs (x_pre)) (t ÷ 10 ) ) ” 
  &&  “ ((t ÷ 10 ) < 100000000) ” 
  &&  “ (0 <= (t ÷ 10 )) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_2_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  (first_digit_state_145 (Zabs (x_pre)) (t ÷ 10 ) )
.

Definition signed_digit_score_entail_wit_2_split_goal_2 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((t ÷ 10 ) < 100000000)
.

Definition signed_digit_score_entail_wit_2_split_goal_3 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t >= 10)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (sum = 0)) (PreH8 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  (0 <= (t ÷ 10 ))
.

Definition signed_digit_score_entail_wit_3_1 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (10 <= retval) ” 
  &&  “ (retval < 100000000) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= retval) ” 
  &&  “ ((INT_MIN + 10 ) <= (sum + t )) ” 
  &&  “ ((sum + t ) <= (INT_MAX - 10 )) ” 
  &&  “ (highest_power10_state x_pre retval 1 (sum + t ) ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (highest_power10_state x_pre retval 1 (0 + t ) ) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_3_1_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  (highest_power10_state x_pre retval 1 (0 + t ) )
.

Definition signed_digit_score_entail_wit_3_2 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (10 <= retval) ” 
  &&  “ (retval < 100000000) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= retval) ” 
  &&  “ ((INT_MIN + 10 ) <= (sum + (-t) )) ” 
  &&  “ ((sum + (-t) ) <= (INT_MAX - 10 )) ” 
  &&  “ (highest_power10_state x_pre retval 1 (sum + (-t) ) ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (highest_power10_state x_pre retval 1 (0 + (-t) ) ) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_3_2_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval >= 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  (highest_power10_state x_pre retval 1 (0 + (-t) ) )
.

Definition signed_digit_score_entail_wit_4 := 
(
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) <= t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (10 <= t) ” 
  &&  “ (t < 100000000) ” 
  &&  “ (1 <= (p * 10 )) ” 
  &&  “ ((p * 10 ) <= t) ” 
  &&  “ ((INT_MIN + 10 ) <= sum) ” 
  &&  “ (sum <= (INT_MAX - 10 )) ” 
  &&  “ (highest_power10_state x_pre t (p * 10 ) sum ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) <= t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  TT && emp 
|--
  “ (highest_power10_state x_pre t (p * 10 ) sum ) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_4_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) <= t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  (highest_power10_state x_pre t (p * 10 ) sum )
.

Definition signed_digit_score_entail_wit_5_1 := 
(
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= (t % ( p ) )) ” 
  &&  “ ((t % ( p ) ) < 100000000) ” 
  &&  “ ((-100) <= sum) ” 
  &&  “ (sum <= 100) ” 
  &&  “ (signed_digit_tail_state x_pre (t % ( p ) ) sum ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  TT && emp 
|--
  “ (signed_digit_tail_state x_pre (t % ( p ) ) sum ) ” 
  &&  “ (sum <= 100) ” 
  &&  “ ((-100) <= sum) ” 
  &&  “ ((t % ( p ) ) < 100000000) ” 
  &&  “ (0 <= (t % ( p ) )) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_5_1_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  (signed_digit_tail_state x_pre (t % ( p ) ) sum )
.

Definition signed_digit_score_entail_wit_5_1_split_goal_2 := 
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  (sum <= 100)
.

Definition signed_digit_score_entail_wit_5_1_split_goal_3 := 
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  ((-100) <= sum)
.

Definition signed_digit_score_entail_wit_5_1_split_goal_4 := 
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  ((t % ( p ) ) < 100000000)
.

Definition signed_digit_score_entail_wit_5_1_split_goal_5 := 
forall (x_pre: Z) (sum: Z) (p: Z) (t: Z) (PreH1 : ((p * 10 ) > t)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (10 <= t)) (PreH6 : (t < 100000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= t)) (PreH9 : ((INT_MIN + 10 ) <= sum)) (PreH10 : (sum <= (INT_MAX - 10 ))) (PreH11 : (highest_power10_state x_pre t p sum )) ,
  (0 <= (t % ( p ) ))
.

Definition signed_digit_score_entail_wit_5_2 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 100000000) ” 
  &&  “ ((-100) <= (sum + t )) ” 
  &&  “ ((sum + t ) <= 100) ” 
  &&  “ (signed_digit_tail_state x_pre 0 (sum + t ) ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (signed_digit_tail_state x_pre 0 (0 + t ) ) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_5_2_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre >= 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  (signed_digit_tail_state x_pre 0 (0 + t ) )
.

Definition signed_digit_score_entail_wit_5_3 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 100000000) ” 
  &&  “ ((-100) <= (sum + (-t) )) ” 
  &&  “ ((sum + (-t) ) <= 100) ” 
  &&  “ (signed_digit_tail_state x_pre 0 (sum + (-t) ) ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (signed_digit_tail_state x_pre 0 (0 + (-t) ) ) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_5_3_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (retval: Z) (PreH1 : (retval < 10)) (PreH2 : (retval = (Zabs (x_pre)))) (PreH3 : (x_pre < 0)) (PreH4 : (t < 10)) (PreH5 : (INT_MIN < x_pre)) (PreH6 : (x_pre < INT_MAX)) (PreH7 : ((Zabs (x_pre)) < 100000000)) (PreH8 : (0 <= t)) (PreH9 : (t < 100000000)) (PreH10 : (sum = 0)) (PreH11 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  (signed_digit_tail_state x_pre 0 (0 + (-t) ) )
.

Definition signed_digit_score_entail_wit_6 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= (t ÷ 10 )) ” 
  &&  “ ((t ÷ 10 ) < 100000000) ” 
  &&  “ ((-100) <= (sum + (t % ( 10 ) ) )) ” 
  &&  “ ((sum + (t % ( 10 ) ) ) <= 100) ” 
  &&  “ (signed_digit_tail_state x_pre (t ÷ 10 ) (sum + (t % ( 10 ) ) ) ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  TT && emp 
|--
  “ (signed_digit_tail_state x_pre (t ÷ 10 ) (sum + (t % ( 10 ) ) ) ) ” 
  &&  “ ((sum + (t % ( 10 ) ) ) <= 100) ” 
  &&  “ ((-100) <= (sum + (t % ( 10 ) ) )) ” 
  &&  “ ((t ÷ 10 ) < 100000000) ” 
  &&  “ (0 <= (t ÷ 10 )) ”
  &&  emp
).

Definition signed_digit_score_entail_wit_6_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  (signed_digit_tail_state x_pre (t ÷ 10 ) (sum + (t % ( 10 ) ) ) )
.

Definition signed_digit_score_entail_wit_6_split_goal_2 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((sum + (t % ( 10 ) ) ) <= 100)
.

Definition signed_digit_score_entail_wit_6_split_goal_3 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((-100) <= (sum + (t % ( 10 ) ) ))
.

Definition signed_digit_score_entail_wit_6_split_goal_4 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  ((t ÷ 10 ) < 100000000)
.

Definition signed_digit_score_entail_wit_6_split_goal_5 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  (0 <= (t ÷ 10 ))
.

Definition signed_digit_score_return_wit_1 := 
(
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  TT && emp 
|--
  “ (signed_digit_score_result x_pre sum ) ”
  &&  emp
) \/
(
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  TT && emp 
|--
  “ (signed_digit_score_result x_pre sum ) ”
  &&  emp
).

Definition signed_digit_score_return_wit_1_split_goal_1 := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) (PreH5 : (0 <= t)) (PreH6 : (t < 100000000)) (PreH7 : ((-100) <= sum)) (PreH8 : (sum <= 100)) (PreH9 : (signed_digit_tail_state x_pre t sum )) ,
  (signed_digit_score_result x_pre sum )
.

Definition signed_digit_score_partial_solve_wit_1_pure := 
forall (x_pre: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (x_pre <= INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
.

Definition signed_digit_score_partial_solve_wit_1_aux := 
forall (x_pre: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (x_pre <= INT_MAX)) (PreH4 : ((Zabs (x_pre)) < 100000000)) ,
  TT && emp 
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
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> (sum + t ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
.

Definition signed_digit_score_partial_solve_wit_2_aux := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (x_pre >= 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 100000000) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x_pre)) t ) ”
  &&  emp
.

Definition signed_digit_score_partial_solve_wit_2 := signed_digit_score_partial_solve_wit_2_pure -> signed_digit_score_partial_solve_wit_2_aux.

Definition signed_digit_score_partial_solve_wit_3_pure := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre < 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (-t) ))
  **  ((( &( "msd" ) )) # Int  |-> t)
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
.

Definition signed_digit_score_partial_solve_wit_3_aux := 
forall (x_pre: Z) (sum: Z) (t: Z) (PreH1 : (x_pre < 0)) (PreH2 : (t < 10)) (PreH3 : (INT_MIN < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : ((Zabs (x_pre)) < 100000000)) (PreH6 : (0 <= t)) (PreH7 : (t < 100000000)) (PreH8 : (sum = 0)) (PreH9 : (first_digit_state_145 (Zabs (x_pre)) t )) ,
  TT && emp 
|--
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (x_pre < 0) ” 
  &&  “ (t < 10) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ ((Zabs (x_pre)) < 100000000) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 100000000) ” 
  &&  “ (sum = 0) ” 
  &&  “ (first_digit_state_145 (Zabs (x_pre)) t ) ”
  &&  emp
.

Definition signed_digit_score_partial_solve_wit_3 := signed_digit_score_partial_solve_wit_3_pure -> signed_digit_score_partial_solve_wit_3_aux.

(*----- Function p145_order_by_points -----*)

Definition p145_order_by_points_safety_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_145_pre input_l )) (PreH8 : (order_by_points_int_range input_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ False ”
.

Definition p145_order_by_points_safety_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ False ”
.

Definition p145_order_by_points_safety_wit_5 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (score_l: (@list Z)) (out: Z) (data: Z) (score: Z) (i: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_145_pre input_l )) (PreH8 : (order_by_points_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : ((i + 1 ) = (Zlength (output_l)))) (PreH12 : ((i + 1 ) = (Zlength (score_l)))) (PreH13 : (order_copy_prefix (i + 1 ) input_l output_l score_l )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 (i + 1 ) score_l )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p145_order_by_points_safety_wit_7 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l)))) (PreH13 : (i = (Zlength (score_l)))) (PreH14 : (order_copy_prefix i input_l output_l score_l )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l)))) (PreH13 : (nums_size_pre = (Zlength (score_l)))) (PreH14 : (order_sort_outer_state i input_l output_l score_l )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_9 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l)))) (PreH15 : (nums_size_pre = (Zlength (score_l)))) (PreH16 : (order_sort_inner_state i j input_l output_l score_l )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_10 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l)))) (PreH15 : (nums_size_pre = (Zlength (score_l)))) (PreH16 : (order_sort_inner_state i j input_l output_l score_l )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_11 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_12 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_13 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_14 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j score_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_15 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_16 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_17 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p145_order_by_points_safety_wit_18 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j output_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p145_order_by_points_safety_wit_19 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre (replace_Znth ((j - 1 )) ((Znth j output_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)))) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p145_order_by_points_safety_wit_20 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) <= (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p145_order_by_points_safety_wit_21 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (score_l: (@list Z)) (out: Z) (data: Z) (score: Z) (i: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_145_pre input_l )) (PreH8 : (order_by_points_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (nums_size_pre = (Zlength (output_l)))) (PreH12 : (nums_size_pre = (Zlength (score_l)))) (PreH13 : (order_sort_outer_state (i + 1 ) input_l output_l score_l )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p145_order_by_points_entail_wit_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (0 = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix 0 input_l output_l score_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 nums_size_pre )
  **  (IntArray.seg retval_3 0 0 score_l )
  **  (IntArray.undef_seg retval_3 0 nums_size_pre )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  TT && emp 
|--
  “ (order_copy_prefix 0 input_l (@nil Z) (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_1_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  (order_copy_prefix 0 input_l (@nil Z) (@nil Z) )
.

Definition p145_order_by_points_entail_wit_1_split_goal_2 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p145_order_by_points_entail_wit_1_split_goal_3 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p145_order_by_points_entail_wit_2 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (signed_digit_score_result (Znth i input_l 0) retval )) (PreH2 : (i < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= nums_size_pre)) (PreH13 : (i = (Zlength (output_l_2)))) (PreH14 : (i = (Zlength (score_l_2)))) (PreH15 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  (IntArray.seg score 0 (i + 1 ) (app (score_l_2) ((cons (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((i + 1 ) = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix (i + 1 ) input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 (i + 1 ) score_l )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (signed_digit_score_result (Znth i input_l 0) retval )) (PreH2 : (i < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= nums_size_pre)) (PreH13 : (i = (Zlength (output_l_2)))) (PreH14 : (i = (Zlength (score_l_2)))) (PreH15 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (order_copy_prefix (i + 1 ) input_l (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) (app (score_l_2) ((cons (retval) ((@nil Z))))) ) ” 
  &&  “ ((i + 1 ) = (Zlength ((app (score_l_2) ((cons (retval) ((@nil Z)))))))) ” 
  &&  “ ((i + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_2_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (signed_digit_score_result (Znth i input_l 0) retval )) (PreH2 : (i < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= nums_size_pre)) (PreH13 : (i = (Zlength (output_l_2)))) (PreH14 : (i = (Zlength (score_l_2)))) (PreH15 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  (order_copy_prefix (i + 1 ) input_l (app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) (app (score_l_2) ((cons (retval) ((@nil Z))))) )
.

Definition p145_order_by_points_entail_wit_2_split_goal_2 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (signed_digit_score_result (Znth i input_l 0) retval )) (PreH2 : (i < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= nums_size_pre)) (PreH13 : (i = (Zlength (output_l_2)))) (PreH14 : (i = (Zlength (score_l_2)))) (PreH15 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  ((i + 1 ) = (Zlength ((app (score_l_2) ((cons (retval) ((@nil Z))))))))
.

Definition p145_order_by_points_entail_wit_2_split_goal_3 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (signed_digit_score_result (Znth i input_l 0) retval )) (PreH2 : (i < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= nums_size_pre)) (PreH13 : (i = (Zlength (output_l_2)))) (PreH14 : (i = (Zlength (score_l_2)))) (PreH15 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  ((i + 1 ) = (Zlength ((app (output_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))))))
.

Definition p145_order_by_points_entail_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (score_l_2: (@list Z)) (out: Z) (data: Z) (score: Z) (i: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_145_pre input_l )) (PreH8 : (order_by_points_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : ((i + 1 ) = (Zlength (output_l_2)))) (PreH12 : ((i + 1 ) = (Zlength (score_l_2)))) (PreH13 : (order_copy_prefix (i + 1 ) input_l output_l_2 score_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l_2 )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 (i + 1 ) score_l_2 )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ ((i + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((i + 1 ) = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix (i + 1 ) input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.seg score 0 (i + 1 ) score_l )
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
.

Definition p145_order_by_points_entail_wit_4 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l_2)))) (PreH13 : (i = (Zlength (score_l_2)))) (PreH14 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 i output_l_2 )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i score_l_2 )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_outer_state 0 input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l_2)))) (PreH13 : (i = (Zlength (score_l_2)))) (PreH14 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (order_sort_outer_state 0 input_l output_l_2 score_l_2 ) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_4_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l_2)))) (PreH13 : (i = (Zlength (score_l_2)))) (PreH14 : (order_copy_prefix i input_l output_l_2 score_l_2 )) ,
  (order_sort_outer_state 0 input_l output_l_2 score_l_2 )
.

Definition p145_order_by_points_entail_wit_5 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l_2)))) (PreH13 : (nums_size_pre = (Zlength (score_l_2)))) (PreH14 : (order_sort_outer_state i input_l output_l_2 score_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full score nums_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i 1 input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l_2)))) (PreH13 : (nums_size_pre = (Zlength (score_l_2)))) (PreH14 : (order_sort_outer_state i input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (order_sort_inner_state i 1 input_l output_l_2 score_l_2 ) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_5_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l_2)))) (PreH13 : (nums_size_pre = (Zlength (score_l_2)))) (PreH14 : (order_sort_outer_state i input_l output_l_2 score_l_2 )) ,
  (order_sort_inner_state i 1 input_l output_l_2 score_l_2 )
.

Definition p145_order_by_points_entail_wit_6 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l_2)))) (PreH15 : (nums_size_pre = (Zlength (score_l_2)))) (PreH16 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full score nums_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_outer_state (i + 1 ) input_l output_l score_l ) ”
  &&  ((( &( "j" ) )) # Int  |-> nums_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l_2)))) (PreH15 : (nums_size_pre = (Zlength (score_l_2)))) (PreH16 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (order_sort_outer_state (i + 1 ) input_l output_l_2 score_l_2 ) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_6_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l_2)))) (PreH15 : (nums_size_pre = (Zlength (score_l_2)))) (PreH16 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (order_sort_outer_state (i + 1 ) input_l output_l_2 score_l_2 )
.

Definition p145_order_by_points_entail_wit_7_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) > (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (IntArray.full data nums_size_pre (replace_Znth ((j - 1 )) ((Znth j output_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l_2 0)) (output_l_2)))) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i (j + 1 ) input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) > (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (order_sort_inner_state i (j + 1 ) input_l (replace_Znth ((j - 1 )) ((Znth j output_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l_2 0)) (output_l_2)))) (replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2)))) ) ” 
  &&  “ (nums_size_pre = (Zlength ((replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2))))))) ” 
  &&  “ (nums_size_pre = (Zlength ((replace_Znth ((j - 1 )) ((Znth j output_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l_2 0)) (output_l_2))))))) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_7_1_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) > (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (order_sort_inner_state i (j + 1 ) input_l (replace_Znth ((j - 1 )) ((Znth j output_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l_2 0)) (output_l_2)))) (replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2)))) )
.

Definition p145_order_by_points_entail_wit_7_1_split_goal_2 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) > (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (nums_size_pre = (Zlength ((replace_Znth ((j - 1 )) ((Znth j score_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l_2 0)) (score_l_2)))))))
.

Definition p145_order_by_points_entail_wit_7_1_split_goal_3 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) > (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (nums_size_pre = (Zlength ((replace_Znth ((j - 1 )) ((Znth j output_l_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) output_l_2 0)) (output_l_2)))))))
.

Definition p145_order_by_points_entail_wit_7_2 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) <= (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (IntArray.full score nums_size_pre score_l_2 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l_2 )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i (j + 1 ) input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) <= (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (order_sort_inner_state i (j + 1 ) input_l output_l_2 score_l_2 ) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_7_2_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l_2 0) <= (Znth j score_l_2 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l_2)))) (PreH16 : (nums_size_pre = (Zlength (score_l_2)))) (PreH17 : (order_sort_inner_state i j input_l output_l_2 score_l_2 )) ,
  (order_sort_inner_state i (j + 1 ) input_l output_l_2 score_l_2 )
.

Definition p145_order_by_points_entail_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (score_l_2: (@list Z)) (out: Z) (data: Z) (score: Z) (i: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (problem_145_pre input_l )) (PreH8 : (order_by_points_int_range input_l )) (PreH9 : (0 <= i)) (PreH10 : (i < nums_size_pre)) (PreH11 : (nums_size_pre = (Zlength (output_l_2)))) (PreH12 : (nums_size_pre = (Zlength (score_l_2)))) (PreH13 : (order_sort_outer_state (i + 1 ) input_l output_l_2 score_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full score nums_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_outer_state (i + 1 ) input_l output_l score_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
.

Definition p145_order_by_points_entail_wit_9 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l_2)))) (PreH13 : (nums_size_pre = (Zlength (score_l_2)))) (PreH14 : (order_sort_outer_state i input_l output_l_2 score_l_2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l_2 )
  **  (IntArray.full score nums_size_pre score_l_2 )
|--
  EX (score_l: (@list Z))  (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (problem_145_spec input_l output_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> nums_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
) \/
(
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l_2)))) (PreH13 : (nums_size_pre = (Zlength (score_l_2)))) (PreH14 : (order_sort_outer_state i input_l output_l_2 score_l_2 )) ,
  TT && emp 
|--
  “ (problem_145_spec input_l output_l_2 ) ”
  &&  emp
).

Definition p145_order_by_points_entail_wit_9_split_goal_1 := 
forall (nums_size_pre: Z) (input_l: (@list Z)) (score_l_2: (@list Z)) (output_l_2: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (nums_size_pre = (Zlength (output_l_2)))) (PreH13 : (nums_size_pre = (Zlength (score_l_2)))) (PreH14 : (order_sort_outer_state i input_l output_l_2 score_l_2 )) ,
  (problem_145_spec input_l output_l_2 )
.

Definition p145_order_by_points_return_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l_2: (@list Z)) (score_l: (@list Z)) (out: Z) (data_2: Z) (score: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (nums_size_pre = (Zlength (output_l_2)))) (PreH8 : (nums_size_pre = (Zlength (score_l)))) (PreH9 : (problem_145_spec input_l output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data_2 nums_size_pre output_l_2 )
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = nums_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_145_spec input_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data output_size output_l )
.

Definition p145_order_by_points_partial_solve_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (PreH1 : (0 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (input_l)))) (PreH4 : (problem_145_pre input_l )) (PreH5 : (order_by_points_int_range input_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_2_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_145_pre input_l )) (PreH6 : (order_by_points_int_range input_l )) ,
  ((( &( "score" ) )) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (nums_size_pre >= 0) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_2_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (input_l)))) (PreH5 : (problem_145_pre input_l )) (PreH6 : (order_by_points_int_range input_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_2 := p145_order_by_points_partial_solve_wit_2_pure -> p145_order_by_points_partial_solve_wit_2_aux.

Definition p145_order_by_points_partial_solve_wit_3_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_145_pre input_l )) (PreH7 : (order_by_points_int_range input_l )) ,
  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ (nums_size_pre >= 0) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_3_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (input_l)))) (PreH6 : (problem_145_pre input_l )) (PreH7 : (order_by_points_int_range input_l )) ,
  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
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
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_3 := p145_order_by_points_partial_solve_wit_3_pure -> p145_order_by_points_partial_solve_wit_3_aux.

Definition p145_order_by_points_partial_solve_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l)))) (PreH13 : (i = (Zlength (score_l)))) (PreH14 : (order_copy_prefix i input_l output_l score_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (i < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (i = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix i input_l output_l score_l ) ”
  &&  (((nums_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
.

Definition p145_order_by_points_partial_solve_wit_5 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l)))) (PreH13 : (i = (Zlength (score_l)))) (PreH14 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i nums_size_pre )
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (i < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (i = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix i input_l output_l score_l ) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
.

Definition p145_order_by_points_partial_solve_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l)))) (PreH13 : (i = (Zlength (score_l)))) (PreH14 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (i < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (i = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix i input_l output_l score_l ) ”
  &&  (((nums_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i nums_pre i 0 nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
.

Definition p145_order_by_points_partial_solve_wit_7_pure := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l)))) (PreH13 : (i = (Zlength (score_l)))) (PreH14 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ ((Zabs ((Znth i input_l 0))) < 100000000) ” 
  &&  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
) \/
(
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (nums_size_pre <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (nums_size_pre >= INT_MIN)) (PreH5 : (i < nums_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (score <> 0)) (PreH9 : (0 <= nums_size_pre)) (PreH10 : (nums_size_pre < INT_MAX)) (PreH11 : (nums_size_pre = (Zlength (input_l)))) (PreH12 : (problem_145_pre input_l )) (PreH13 : (order_by_points_int_range input_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= nums_size_pre)) (PreH16 : (i = (Zlength (output_l)))) (PreH17 : (i = (Zlength (score_l)))) (PreH18 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ ((Zabs ((Znth i input_l 0))) < 100000000) ”
).

Definition p145_order_by_points_partial_solve_wit_7_pure_split_goal_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (nums_size_pre <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (nums_size_pre >= INT_MIN)) (PreH5 : (i < nums_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (score <> 0)) (PreH9 : (0 <= nums_size_pre)) (PreH10 : (nums_size_pre < INT_MAX)) (PreH11 : (nums_size_pre = (Zlength (input_l)))) (PreH12 : (problem_145_pre input_l )) (PreH13 : (order_by_points_int_range input_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= nums_size_pre)) (PreH16 : (i = (Zlength (output_l)))) (PreH17 : (i = (Zlength (score_l)))) (PreH18 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p145_order_by_points_partial_solve_wit_7_pure_split_goal_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (nums_size_pre <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (nums_size_pre >= INT_MIN)) (PreH5 : (i < nums_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (score <> 0)) (PreH9 : (0 <= nums_size_pre)) (PreH10 : (nums_size_pre < INT_MAX)) (PreH11 : (nums_size_pre = (Zlength (input_l)))) (PreH12 : (problem_145_pre input_l )) (PreH13 : (order_by_points_int_range input_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= nums_size_pre)) (PreH16 : (i = (Zlength (output_l)))) (PreH17 : (i = (Zlength (score_l)))) (PreH18 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ ((Znth i input_l 0) < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_7_pure_split_goal_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (nums_size_pre <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (nums_size_pre >= INT_MIN)) (PreH5 : (i < nums_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (score <> 0)) (PreH9 : (0 <= nums_size_pre)) (PreH10 : (nums_size_pre < INT_MAX)) (PreH11 : (nums_size_pre = (Zlength (input_l)))) (PreH12 : (problem_145_pre input_l )) (PreH13 : (order_by_points_int_range input_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= nums_size_pre)) (PreH16 : (i = (Zlength (output_l)))) (PreH17 : (i = (Zlength (score_l)))) (PreH18 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_7_pure_split_goal_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (nums_size_pre <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (nums_size_pre >= INT_MIN)) (PreH5 : (i < nums_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (score <> 0)) (PreH9 : (0 <= nums_size_pre)) (PreH10 : (nums_size_pre < INT_MAX)) (PreH11 : (nums_size_pre = (Zlength (input_l)))) (PreH12 : (problem_145_pre input_l )) (PreH13 : (order_by_points_int_range input_l )) (PreH14 : (0 <= i)) (PreH15 : (i <= nums_size_pre)) (PreH16 : (i = (Zlength (output_l)))) (PreH17 : (i = (Zlength (score_l)))) (PreH18 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ ((Zabs ((Znth i input_l 0))) < 100000000) ”
.

Definition p145_order_by_points_partial_solve_wit_7_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i <= nums_size_pre)) (PreH12 : (i = (Zlength (output_l)))) (PreH13 : (i = (Zlength (score_l)))) (PreH14 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ ((Zabs ((Znth i input_l 0))) < 100000000) ” 
  &&  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (i = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix i input_l output_l score_l ) ”
  &&  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
.

Definition p145_order_by_points_partial_solve_wit_7 := p145_order_by_points_partial_solve_wit_7_pure -> p145_order_by_points_partial_solve_wit_7_aux.

Definition p145_order_by_points_partial_solve_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (i: Z) (score: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (signed_digit_score_result (Znth i input_l 0) retval )) (PreH2 : (i < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i <= nums_size_pre)) (PreH13 : (i = (Zlength (output_l)))) (PreH14 : (i = (Zlength (score_l)))) (PreH15 : (order_copy_prefix i input_l output_l score_l )) ,
  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
  **  (IntArray.undef_seg score i nums_size_pre )
|--
  “ (signed_digit_score_result (Znth i input_l 0) retval ) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (i = (Zlength (score_l))) ” 
  &&  “ (order_copy_prefix i input_l output_l score_l ) ”
  &&  (((score + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg score (i + 1 ) nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (output_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) nums_size_pre )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.seg score 0 i score_l )
.

Definition p145_order_by_points_partial_solve_wit_9 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l)))) (PreH15 : (nums_size_pre = (Zlength (score_l)))) (PreH16 : (order_sort_inner_state i j input_l output_l score_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((score + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) score_l 0))
  **  (IntArray.missing_i score (j - 1 ) 0 nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_10 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : (j < nums_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (score <> 0)) (PreH5 : (0 <= nums_size_pre)) (PreH6 : (nums_size_pre < INT_MAX)) (PreH7 : (nums_size_pre = (Zlength (input_l)))) (PreH8 : (problem_145_pre input_l )) (PreH9 : (order_by_points_int_range input_l )) (PreH10 : (0 <= i)) (PreH11 : (i < nums_size_pre)) (PreH12 : (1 <= j)) (PreH13 : (j <= nums_size_pre)) (PreH14 : (nums_size_pre = (Zlength (output_l)))) (PreH15 : (nums_size_pre = (Zlength (score_l)))) (PreH16 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((score + (j * sizeof(INT)))) # Int  |-> (Znth j score_l 0))
  **  (IntArray.missing_i score j 0 nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_11 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((score + (j * sizeof(INT)))) # Int  |-> (Znth j score_l 0))
  **  (IntArray.missing_i score j 0 nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_12 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((score + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) score_l 0))
  **  (IntArray.missing_i score (j - 1 ) 0 nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_13 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((score + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i score j 0 nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_14 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((score + ((j - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i score (j - 1 ) 0 nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
.

Definition p145_order_by_points_partial_solve_wit_15 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((data + (j * sizeof(INT)))) # Int  |-> (Znth j output_l 0))
  **  (IntArray.missing_i data j 0 nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_16 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) output_l 0))
  **  (IntArray.missing_i data (j - 1 ) 0 nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_17 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((data + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data j 0 nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_18 := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (score_l: (@list Z)) (output_l: (@list Z)) (j: Z) (i: Z) (score: Z) (data: Z) (out: Z) (PreH1 : ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0))) (PreH2 : (j < nums_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (score <> 0)) (PreH6 : (0 <= nums_size_pre)) (PreH7 : (nums_size_pre < INT_MAX)) (PreH8 : (nums_size_pre = (Zlength (input_l)))) (PreH9 : (problem_145_pre input_l )) (PreH10 : (order_by_points_int_range input_l )) (PreH11 : (0 <= i)) (PreH12 : (i < nums_size_pre)) (PreH13 : (1 <= j)) (PreH14 : (j <= nums_size_pre)) (PreH15 : (nums_size_pre = (Zlength (output_l)))) (PreH16 : (nums_size_pre = (Zlength (score_l)))) (PreH17 : (order_sort_inner_state i j input_l output_l score_l )) ,
  (IntArray.full data nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
|--
  “ ((Znth (j - 1 ) score_l 0) > (Znth j score_l 0)) ” 
  &&  “ (j < nums_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_145_pre input_l ) ” 
  &&  “ (order_by_points_int_range input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= nums_size_pre) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (order_sort_inner_state i j input_l output_l score_l ) ”
  &&  (((data + ((j - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data (j - 1 ) 0 nums_size_pre (replace_Znth (j) ((Znth (j - 1 ) output_l 0)) (output_l)) )
  **  (IntArray.full score nums_size_pre (replace_Znth ((j - 1 )) ((Znth j score_l 0)) ((replace_Znth (j) ((Znth (j - 1 ) score_l 0)) (score_l)))) )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
.

Definition p145_order_by_points_partial_solve_wit_19_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (score_l: (@list Z)) (out: Z) (data: Z) (score: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (nums_size_pre = (Zlength (output_l)))) (PreH8 : (nums_size_pre = (Zlength (score_l)))) (PreH9 : (problem_145_spec input_l output_l )) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "i" ) )) # Int  |-> nums_size_pre)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ”
.

Definition p145_order_by_points_partial_solve_wit_19_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (input_l: (@list Z)) (output_l: (@list Z)) (score_l: (@list Z)) (out: Z) (data: Z) (score: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (score <> 0)) (PreH4 : (0 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (input_l)))) (PreH7 : (nums_size_pre = (Zlength (output_l)))) (PreH8 : (nums_size_pre = (Zlength (score_l)))) (PreH9 : (problem_145_spec input_l output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
  **  (IntArray.full score nums_size_pre score_l )
|--
  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (score <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (input_l))) ” 
  &&  “ (nums_size_pre = (Zlength (output_l))) ” 
  &&  “ (nums_size_pre = (Zlength (score_l))) ” 
  &&  “ (problem_145_spec input_l output_l ) ”
  &&  (IntArray.full score nums_size_pre score_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full nums_pre nums_size_pre input_l )
  **  (IntArray.full data nums_size_pre output_l )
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
Axiom proof_of_signed_digit_score_entail_wit_4 : signed_digit_score_entail_wit_4.
Axiom proof_of_signed_digit_score_entail_wit_5_1 : signed_digit_score_entail_wit_5_1.
Axiom proof_of_signed_digit_score_entail_wit_5_2 : signed_digit_score_entail_wit_5_2.
Axiom proof_of_signed_digit_score_entail_wit_5_3 : signed_digit_score_entail_wit_5_3.
Axiom proof_of_signed_digit_score_entail_wit_6 : signed_digit_score_entail_wit_6.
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
Axiom proof_of_p145_order_by_points_entail_wit_8 : p145_order_by_points_entail_wit_8.
Axiom proof_of_p145_order_by_points_entail_wit_9 : p145_order_by_points_entail_wit_9.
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
