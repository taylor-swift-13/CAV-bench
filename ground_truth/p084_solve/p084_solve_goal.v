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
Require Import string_bridge.
Require Import p084_solve.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p084_solve -----*)

Definition p084_solve_safety_wit_1 := 
forall (N_pre: Z) (PreH1 : (0 <= N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (problem_84_pre N_pre )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_2 := 
forall (N_pre: Z) (PreH1 : (N_pre = 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_3 := 
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_4 := 
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_5 := 
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_6 := 
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_7 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_8 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_9 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "orig" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_10 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "bits" ) )) # Int  |->_)
  **  ((( &( "orig" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_11 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_12 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_13 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_14 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "bits" ) )) # Int  |-> 0)
  **  ((( &( "orig" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_15 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (0 <= x)) (PreH4 : (x <= N_pre)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_16 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((sum + (x % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (x % ( 10 ) ) )) ”
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((sum + (x % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (x % ( 10 ) ) )) ”
).

Definition p084_solve_safety_wit_16_split_goal_1 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((sum + (x % ( 10 ) ) ) <= INT_MAX) ”
.

Definition p084_solve_safety_wit_16_split_goal_2 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((INT_MIN) <= (sum + (x % ( 10 ) ) )) ”
.

Definition p084_solve_safety_wit_17 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_18 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_19 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_20 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_21 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (0 <= sum)) (PreH5 : (sum <= 10000)) (PreH6 : (num = 0)) (PreH7 : (orig = 0)) (PreH8 : (bits = 0)) (PreH9 : (t = 0)) (PreH10 : (total = 0)) (PreH11 : (i = 0)) (PreH12 : (out = 0)) (PreH13 : (decimal_sum_value N_pre sum )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_22 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (sum = 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_value N_pre sum )) ,
  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_23 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_24 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_25 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_26 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_27 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (orig = num)) (PreH7 : (0 < num)) (PreH8 : (num <= 10000)) (PreH9 : (0 <= t)) (PreH10 : (0 <= bits)) (PreH11 : (bits < INT_MAX)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_28 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((bits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 1 )) ”
.

Definition p084_solve_safety_wit_29 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_30 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_31 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_32 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((bits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 1 )) ”
.

Definition p084_solve_safety_wit_33 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_34 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (sum = orig)) (PreH7 : (decimal_sum_value N_pre sum )) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num <= 10000)) (PreH11 : (0 <= t)) (PreH12 : (0 <= bits)) (PreH13 : (bits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t bits )) ,
  (CharArray.undef_full retval (bits + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_35 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_36 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p084_solve_safety_wit_36_split_goal_1 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p084_solve_safety_wit_36_split_goal_2 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p084_solve_safety_wit_37 := 
forall (N_pre: Z) (out: Z) (out_l: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (t = 0)) (PreH9 : (i = (total + 1 ))) (PreH10 : (total = (Zlength ((binary_digits (orig)))))) (PreH11 : (0 <= bits)) (PreH12 : (bits <= total)) (PreH13 : (0 <= num)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num bits out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_38 := 
forall (N_pre: Z) (out: Z) (out_l: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (num > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num bits out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((bits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits - 1 )) ”
.

Definition p084_solve_safety_wit_39 := 
forall (N_pre: Z) (out: Z) (out_l: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (num > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num bits out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_40 := 
(
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
) \/
(
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
).

Definition p084_solve_safety_wit_40_split_goal_1 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ”
.

Definition p084_solve_safety_wit_40_split_goal_2 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p084_solve_safety_wit_41 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_42 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_43 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_44 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= bits)) (PreH14 : (bits < total)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (bits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) ((@nil Z))))))) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_45 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= bits)) (PreH14 : (bits < total)) (PreH15 : ((Zlength (out_l)) = total)) (PreH16 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (bits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) ((@nil Z))))))) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_entail_wit_1 := 
(
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  TT && emp 
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= N_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10000) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (decimal_sum_state N_pre N_pre 0 ) ”
  &&  emp
) \/
(
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  TT && emp 
|--
  “ (decimal_sum_state N_pre N_pre 0 ) ”
  &&  emp
).

Definition p084_solve_entail_wit_1_split_goal_1 := 
forall (N_pre: Z) (PreH1 : (N_pre <> 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  (decimal_sum_state N_pre N_pre 0 )
.

Definition p084_solve_entail_wit_2 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  TT && emp 
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (0 <= (x ÷ 10 )) ” 
  &&  “ ((x ÷ 10 ) <= N_pre) ” 
  &&  “ (0 <= (sum + (x % ( 10 ) ) )) ” 
  &&  “ ((sum + (x % ( 10 ) ) ) <= 10000) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_state N_pre (x ÷ 10 ) (sum + (x % ( 10 ) ) ) ) ”
  &&  emp
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  TT && emp 
|--
  “ (decimal_sum_state N_pre (x ÷ 10 ) (sum + (x % ( 10 ) ) ) ) ” 
  &&  “ ((sum + (x % ( 10 ) ) ) <= 10000) ” 
  &&  “ (0 <= (sum + (x % ( 10 ) ) )) ” 
  &&  “ ((x ÷ 10 ) <= N_pre) ” 
  &&  “ (0 <= (x ÷ 10 )) ”
  &&  emp
).

Definition p084_solve_entail_wit_2_split_goal_1 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  (decimal_sum_state N_pre (x ÷ 10 ) (sum + (x % ( 10 ) ) ) )
.

Definition p084_solve_entail_wit_2_split_goal_2 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((sum + (x % ( 10 ) ) ) <= 10000)
.

Definition p084_solve_entail_wit_2_split_goal_3 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  (0 <= (sum + (x % ( 10 ) ) ))
.

Definition p084_solve_entail_wit_2_split_goal_4 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  ((x ÷ 10 ) <= N_pre)
.

Definition p084_solve_entail_wit_2_split_goal_5 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  (0 <= (x ÷ 10 ))
.

Definition p084_solve_entail_wit_3 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  TT && emp 
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ”
  &&  emp
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  TT && emp 
|--
  “ (decimal_sum_value N_pre sum ) ”
  &&  emp
).

Definition p084_solve_entail_wit_3_split_goal_1 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (PreH1 : (x <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (0 <= x)) (PreH5 : (x <= N_pre)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_state N_pre x sum )) ,
  (decimal_sum_value N_pre sum )
.

Definition p084_solve_entail_wit_4 := 
(
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (sum <> 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_value N_pre sum )) ,
  TT && emp 
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = sum) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (sum = sum) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state sum sum bits ) ”
  &&  emp
) \/
(
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (sum <> 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_value N_pre sum )) ,
  TT && emp 
|--
  “ (binary_count_state sum sum 0 ) ”
  &&  emp
).

Definition p084_solve_entail_wit_4_split_goal_1 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (sum <> 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_value N_pre sum )) ,
  (binary_count_state sum sum 0 )
.

Definition p084_solve_entail_wit_5 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  TT && emp 
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (0 <= (t ÷ 2 )) ” 
  &&  “ (0 <= (bits + 1 )) ” 
  &&  “ ((bits + 1 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state num (t ÷ 2 ) (bits + 1 ) ) ”
  &&  emp
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  TT && emp 
|--
  “ (binary_count_state num (t ÷ 2 ) (bits + 1 ) ) ” 
  &&  “ ((bits + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (t ÷ 2 )) ”
  &&  emp
).

Definition p084_solve_entail_wit_5_split_goal_1 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  (binary_count_state num (t ÷ 2 ) (bits + 1 ) )
.

Definition p084_solve_entail_wit_5_split_goal_2 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((bits + 1 ) < INT_MAX)
.

Definition p084_solve_entail_wit_5_split_goal_3 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  (0 <= (t ÷ 2 ))
.

Definition p084_solve_entail_wit_6 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (sum = orig)) (PreH7 : (decimal_sum_value N_pre sum )) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num <= 10000)) (PreH11 : (0 <= t)) (PreH12 : (0 <= bits)) (PreH13 : (bits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t bits )) ,
  (CharArray.undef_full retval (bits + 1 ) )
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = (Zlength ((binary_digits (num))))) ” 
  &&  “ (bits = bits) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (bits + 1 )) ”
  &&  (CharArray.full retval 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg retval 0 (bits + 1 ) )
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (sum = orig)) (PreH7 : (decimal_sum_value N_pre sum )) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num <= 10000)) (PreH11 : (0 <= t)) (PreH12 : (0 <= bits)) (PreH13 : (bits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t bits )) ,
  TT && emp 
|--
  “ (bits = (Zlength ((binary_digits (num))))) ” 
  &&  “ ((repeat_Z (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition p084_solve_entail_wit_6_split_goal_1 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (sum = orig)) (PreH7 : (decimal_sum_value N_pre sum )) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num <= 10000)) (PreH11 : (0 <= t)) (PreH12 : (0 <= bits)) (PreH13 : (bits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t bits )) ,
  (bits = (Zlength ((binary_digits (num)))))
.

Definition p084_solve_entail_wit_6_split_goal_2 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (sum = orig)) (PreH7 : (decimal_sum_value N_pre sum )) (PreH8 : (orig = num)) (PreH9 : (0 < num)) (PreH10 : (num <= 10000)) (PreH11 : (0 <= t)) (PreH12 : (0 <= bits)) (PreH13 : (bits < INT_MAX)) (PreH14 : (total = 0)) (PreH15 : (i = 0)) (PreH16 : (out = 0)) (PreH17 : (binary_count_state num t bits )) ,
  ((repeat_Z (0) (0)) = (@nil Z))
.

Definition p084_solve_entail_wit_7 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
) \/
(
forall (N_pre: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  TT && emp 
|--
  “ ((app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) = (repeat_Z (0) ((i + 1 )))) ”
  &&  emp
).

Definition p084_solve_entail_wit_7_split_goal_1 := 
forall (N_pre: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  ((app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) = (repeat_Z (0) ((i + 1 ))))
.

Definition p084_solve_entail_wit_8 := 
(
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i > total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (bits = total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state num num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i > total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (bits = total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state num num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p084_solve_entail_wit_9 := 
(
forall (N_pre: Z) (out_l_2: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (orig = num)) (PreH7 : (0 < num)) (PreH8 : (num <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : ((Zlength (out_l_2)) = total)) (PreH14 : (binary_fill_full_state num num bits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (out_l_2: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (orig = num)) (PreH7 : (0 < num)) (PreH8 : (num <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : ((Zlength (out_l_2)) = total)) (PreH14 : (binary_fill_full_state num num bits out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((app (out_l_2) ((cons (0) ((@nil Z))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (0 <= (Zlength (out_l_2))) ” 
  &&  “ ((Zlength (out_l_2)) <= (Zlength ((binary_digits (num))))) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits (num))))) ” 
  &&  “ (binary_fill_full_state num num (Zlength (out_l_2)) out_l ) ”
  &&  emp
).

Definition p084_solve_entail_wit_10 := 
(
forall (N_pre: Z) (out: Z) (out_l_2: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (num > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num bits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (0 < num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= (bits - 1 )) ” 
  &&  “ ((bits - 1 ) < total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig num ((bits - 1 ) + 1 ) out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (out_l_2: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (num > 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num bits out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((app (out_l_2) ((cons (0) ((@nil Z))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (0 < num) ” 
  &&  “ (0 <= (bits - 1 )) ” 
  &&  “ ((bits - 1 ) < (Zlength ((binary_digits (orig))))) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (binary_fill_full_state orig num ((bits - 1 ) + 1 ) out_l ) ”
  &&  emp
).

Definition p084_solve_entail_wit_11 := 
(
forall (N_pre: Z) (out_l_2: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= bits)) (PreH14 : (bits < total)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num (bits + 1 ) out_l_2 )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (bits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l_2) ((cons (0) ((@nil Z))))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig (num ÷ 2 ) bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (out_l_2: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (0 < num)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= bits)) (PreH14 : (bits < total)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num (bits + 1 ) out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((replace_Znth (bits) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l_2) ((cons (0) ((@nil Z))))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (bits <= (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (binary_fill_full_state orig (num ÷ 2 ) bits out_l ) ”
  &&  emp
).

Definition p084_solve_return_wit_1 := 
(
forall (N_pre: Z) (out: Z) (out_l_2: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (num <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (0 < orig)) (PreH8 : (orig <= 10000)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits <= total)) (PreH14 : (0 <= num)) (PreH15 : ((Zlength (out_l_2)) = total)) (PreH16 : (binary_fill_full_state orig num bits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (out: Z) (out_l_2: (@list Z)) (num: Z) (bits: Z) (total: Z) (i: Z) (t: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (num <= 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (sum = orig)) (PreH7 : (decimal_sum_value N_pre sum )) (PreH8 : (0 < orig)) (PreH9 : (orig <= 10000)) (PreH10 : (t = 0)) (PreH11 : (i = (total + 1 ))) (PreH12 : (total = (Zlength ((binary_digits (orig)))))) (PreH13 : (0 <= bits)) (PreH14 : (bits <= total)) (PreH15 : (0 <= num)) (PreH16 : ((Zlength (out_l_2)) = total)) (PreH17 : (binary_fill_full_state orig num bits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p084_solve_return_wit_2 := 
(
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p084_solve_return_wit_3 := 
(
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p084_solve_partial_solve_wit_1_pure := 
forall (N_pre: Z) (PreH1 : (N_pre = 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (2 > 0) ”
.

Definition p084_solve_partial_solve_wit_1_aux := 
forall (N_pre: Z) (PreH1 : (N_pre = 0)) (PreH2 : (0 <= N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (problem_84_pre N_pre )) ,
  TT && emp 
|--
  “ (2 > 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_1 := p084_solve_partial_solve_wit_1_pure -> p084_solve_partial_solve_wit_1_aux.

Definition p084_solve_partial_solve_wit_2 := 
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg retval 1 2 )
.

Definition p084_solve_partial_solve_wit_3 := 
forall (N_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (N_pre = 0)) (PreH3 : (0 <= N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (problem_84_pre N_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 1 2 )
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
.

Definition p084_solve_partial_solve_wit_4_pure := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (sum = 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_value N_pre sum )) ,
  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 > 0) ”
.

Definition p084_solve_partial_solve_wit_4_aux := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (PreH1 : (sum = 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (0 <= sum)) (PreH6 : (sum <= 10000)) (PreH7 : (num = 0)) (PreH8 : (orig = 0)) (PreH9 : (bits = 0)) (PreH10 : (t = 0)) (PreH11 : (total = 0)) (PreH12 : (i = 0)) (PreH13 : (out = 0)) (PreH14 : (decimal_sum_value N_pre sum )) ,
  TT && emp 
|--
  “ (2 > 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_4 := p084_solve_partial_solve_wit_4_pure -> p084_solve_partial_solve_wit_4_aux.

Definition p084_solve_partial_solve_wit_5 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg retval 1 2 )
.

Definition p084_solve_partial_solve_wit_6 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (sum = 0)) (PreH3 : (0 < N_pre)) (PreH4 : (N_pre <= 10000)) (PreH5 : (x = 0)) (PreH6 : (0 <= sum)) (PreH7 : (sum <= 10000)) (PreH8 : (num = 0)) (PreH9 : (orig = 0)) (PreH10 : (bits = 0)) (PreH11 : (t = 0)) (PreH12 : (total = 0)) (PreH13 : (i = 0)) (PreH14 : (out = 0)) (PreH15 : (decimal_sum_value N_pre sum )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ”
  &&  (((retval + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 1 2 )
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
.

Definition p084_solve_partial_solve_wit_7_pure := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((bits + 1 ) > 0) ”
.

Definition p084_solve_partial_solve_wit_7_aux := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (0 <= t)) (PreH11 : (0 <= bits)) (PreH12 : (bits < INT_MAX)) (PreH13 : (total = 0)) (PreH14 : (i = 0)) (PreH15 : (out = 0)) (PreH16 : (binary_count_state num t bits )) ,
  TT && emp 
|--
  “ ((bits + 1 ) > 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state num t bits ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_7 := p084_solve_partial_solve_wit_7_pure -> p084_solve_partial_solve_wit_7_aux.

Definition p084_solve_partial_solve_wit_8 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (num: Z) (orig: Z) (sum: Z) (x: Z) (PreH1 : (i <= total)) (PreH2 : (0 < N_pre)) (PreH3 : (N_pre <= 10000)) (PreH4 : (x = 0)) (PreH5 : (sum = orig)) (PreH6 : (decimal_sum_value N_pre sum )) (PreH7 : (orig = num)) (PreH8 : (0 < num)) (PreH9 : (num <= 10000)) (PreH10 : (t = 0)) (PreH11 : (total = (Zlength ((binary_digits (num)))))) (PreH12 : (bits = total)) (PreH13 : (0 <= i)) (PreH14 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (orig = num) ” 
  &&  “ (0 < num) ” 
  &&  “ (num <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = (Zlength ((binary_digits (num))))) ” 
  &&  “ (bits = total) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p084_solve_partial_solve_wit_9 := 
forall (N_pre: Z) (out_l: (@list Z)) (x: Z) (sum: Z) (orig: Z) (num: Z) (t: Z) (i: Z) (total: Z) (bits: Z) (out: Z) (PreH1 : (0 < N_pre)) (PreH2 : (N_pre <= 10000)) (PreH3 : (x = 0)) (PreH4 : (sum = orig)) (PreH5 : (decimal_sum_value N_pre sum )) (PreH6 : (0 < orig)) (PreH7 : (orig <= 10000)) (PreH8 : (0 < num)) (PreH9 : (t = 0)) (PreH10 : (i = (total + 1 ))) (PreH11 : (total = (Zlength ((binary_digits (orig)))))) (PreH12 : (0 <= bits)) (PreH13 : (bits < total)) (PreH14 : ((Zlength (out_l)) = total)) (PreH15 : (binary_fill_full_state orig num (bits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (x = 0) ” 
  &&  “ (sum = orig) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (0 < num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((binary_digits (orig))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits < total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (binary_fill_full_state orig num (bits + 1 ) out_l ) ”
  &&  (((out + (bits * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i out bits 0 (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p084_solve_safety_wit_1 : p084_solve_safety_wit_1.
Axiom proof_of_p084_solve_safety_wit_2 : p084_solve_safety_wit_2.
Axiom proof_of_p084_solve_safety_wit_3 : p084_solve_safety_wit_3.
Axiom proof_of_p084_solve_safety_wit_4 : p084_solve_safety_wit_4.
Axiom proof_of_p084_solve_safety_wit_5 : p084_solve_safety_wit_5.
Axiom proof_of_p084_solve_safety_wit_6 : p084_solve_safety_wit_6.
Axiom proof_of_p084_solve_safety_wit_7 : p084_solve_safety_wit_7.
Axiom proof_of_p084_solve_safety_wit_8 : p084_solve_safety_wit_8.
Axiom proof_of_p084_solve_safety_wit_9 : p084_solve_safety_wit_9.
Axiom proof_of_p084_solve_safety_wit_10 : p084_solve_safety_wit_10.
Axiom proof_of_p084_solve_safety_wit_11 : p084_solve_safety_wit_11.
Axiom proof_of_p084_solve_safety_wit_12 : p084_solve_safety_wit_12.
Axiom proof_of_p084_solve_safety_wit_13 : p084_solve_safety_wit_13.
Axiom proof_of_p084_solve_safety_wit_14 : p084_solve_safety_wit_14.
Axiom proof_of_p084_solve_safety_wit_15 : p084_solve_safety_wit_15.
Axiom proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Axiom proof_of_p084_solve_safety_wit_17 : p084_solve_safety_wit_17.
Axiom proof_of_p084_solve_safety_wit_18 : p084_solve_safety_wit_18.
Axiom proof_of_p084_solve_safety_wit_19 : p084_solve_safety_wit_19.
Axiom proof_of_p084_solve_safety_wit_20 : p084_solve_safety_wit_20.
Axiom proof_of_p084_solve_safety_wit_21 : p084_solve_safety_wit_21.
Axiom proof_of_p084_solve_safety_wit_22 : p084_solve_safety_wit_22.
Axiom proof_of_p084_solve_safety_wit_23 : p084_solve_safety_wit_23.
Axiom proof_of_p084_solve_safety_wit_24 : p084_solve_safety_wit_24.
Axiom proof_of_p084_solve_safety_wit_25 : p084_solve_safety_wit_25.
Axiom proof_of_p084_solve_safety_wit_26 : p084_solve_safety_wit_26.
Axiom proof_of_p084_solve_safety_wit_27 : p084_solve_safety_wit_27.
Axiom proof_of_p084_solve_safety_wit_28 : p084_solve_safety_wit_28.
Axiom proof_of_p084_solve_safety_wit_29 : p084_solve_safety_wit_29.
Axiom proof_of_p084_solve_safety_wit_30 : p084_solve_safety_wit_30.
Axiom proof_of_p084_solve_safety_wit_31 : p084_solve_safety_wit_31.
Axiom proof_of_p084_solve_safety_wit_32 : p084_solve_safety_wit_32.
Axiom proof_of_p084_solve_safety_wit_33 : p084_solve_safety_wit_33.
Axiom proof_of_p084_solve_safety_wit_34 : p084_solve_safety_wit_34.
Axiom proof_of_p084_solve_safety_wit_35 : p084_solve_safety_wit_35.
Axiom proof_of_p084_solve_safety_wit_36 : p084_solve_safety_wit_36.
Axiom proof_of_p084_solve_safety_wit_37 : p084_solve_safety_wit_37.
Axiom proof_of_p084_solve_safety_wit_38 : p084_solve_safety_wit_38.
Axiom proof_of_p084_solve_safety_wit_39 : p084_solve_safety_wit_39.
Axiom proof_of_p084_solve_safety_wit_40 : p084_solve_safety_wit_40.
Axiom proof_of_p084_solve_safety_wit_41 : p084_solve_safety_wit_41.
Axiom proof_of_p084_solve_safety_wit_42 : p084_solve_safety_wit_42.
Axiom proof_of_p084_solve_safety_wit_43 : p084_solve_safety_wit_43.
Axiom proof_of_p084_solve_safety_wit_44 : p084_solve_safety_wit_44.
Axiom proof_of_p084_solve_safety_wit_45 : p084_solve_safety_wit_45.
Axiom proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Axiom proof_of_p084_solve_entail_wit_2 : p084_solve_entail_wit_2.
Axiom proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Axiom proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Axiom proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Axiom proof_of_p084_solve_entail_wit_6 : p084_solve_entail_wit_6.
Axiom proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Axiom proof_of_p084_solve_entail_wit_8 : p084_solve_entail_wit_8.
Axiom proof_of_p084_solve_entail_wit_9 : p084_solve_entail_wit_9.
Axiom proof_of_p084_solve_entail_wit_10 : p084_solve_entail_wit_10.
Axiom proof_of_p084_solve_entail_wit_11 : p084_solve_entail_wit_11.
Axiom proof_of_p084_solve_return_wit_1 : p084_solve_return_wit_1.
Axiom proof_of_p084_solve_return_wit_2 : p084_solve_return_wit_2.
Axiom proof_of_p084_solve_return_wit_3 : p084_solve_return_wit_3.
Axiom proof_of_p084_solve_partial_solve_wit_1_pure : p084_solve_partial_solve_wit_1_pure.
Axiom proof_of_p084_solve_partial_solve_wit_1 : p084_solve_partial_solve_wit_1.
Axiom proof_of_p084_solve_partial_solve_wit_2 : p084_solve_partial_solve_wit_2.
Axiom proof_of_p084_solve_partial_solve_wit_3 : p084_solve_partial_solve_wit_3.
Axiom proof_of_p084_solve_partial_solve_wit_4_pure : p084_solve_partial_solve_wit_4_pure.
Axiom proof_of_p084_solve_partial_solve_wit_4 : p084_solve_partial_solve_wit_4.
Axiom proof_of_p084_solve_partial_solve_wit_5 : p084_solve_partial_solve_wit_5.
Axiom proof_of_p084_solve_partial_solve_wit_6 : p084_solve_partial_solve_wit_6.
Axiom proof_of_p084_solve_partial_solve_wit_7_pure : p084_solve_partial_solve_wit_7_pure.
Axiom proof_of_p084_solve_partial_solve_wit_7 : p084_solve_partial_solve_wit_7.
Axiom proof_of_p084_solve_partial_solve_wit_8 : p084_solve_partial_solve_wit_8.
Axiom proof_of_p084_solve_partial_solve_wit_9 : p084_solve_partial_solve_wit_9.

End VC_Correct.
