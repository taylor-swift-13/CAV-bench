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
Require Import base_conversion_lib.
Require Import binary_digits_lib.
Require Import p084_solve.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p084_solve -----*)

Definition p084_solve_safety_wit_1 := 
forall (N_pre: Z) ,
  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_2 := 
forall (N_pre: Z) ,
  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_3 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_4 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_5 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_6 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_7 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_8 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_9 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "orig" ) )) # Int  |->_)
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
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "bits" ) )) # Int  |->_)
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
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "t" ) )) # Int  |->_)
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
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "total" ) )) # Int  |->_)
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
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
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
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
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
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_16 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((sum + (x % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (x % ( 10 ) ) )) ”
.

Definition p084_solve_safety_wit_17 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_18 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_19 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_20 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_21 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) ,
  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_22 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) ,
  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_23 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_24 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_25 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_26 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_27 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  (CharArray.undef_full retval (bits + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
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
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p084_solve_safety_wit_37 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_38 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((bits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits - 1 )) ”
.

Definition p084_solve_safety_wit_39 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_40 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p084_solve_safety_wit_41 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_42 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_43 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_44 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((bits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_45 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((bits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_entail_wit_1 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (problem_84_pre N_pre ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 1)) -> ((Znth (k) ((cons (48) (nil))) (0)) <> 0)) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ ((Zlength ((cons (48) (nil)))) = 1) ” 
  &&  “ (problem_84_spec N_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full retval 2 (cons (48) ((cons (0) (nil)))) )
.

Definition p084_solve_entail_wit_2 := 
forall (N_pre: Z) ,
  “ (N_pre <> 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
|--
  “ (N_pre >= 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10000) ” 
  &&  “ (decimal_sum_state N_pre N_pre 0 ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
.

Definition p084_solve_entail_wit_3 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x > 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
|--
  “ ((x ÷ 10 ) >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= (sum + (x % ( 10 ) ) )) ” 
  &&  “ ((sum + (x % ( 10 ) ) ) <= 10000) ” 
  &&  “ (decimal_sum_state N_pre (x ÷ 10 ) (sum + (x % ( 10 ) ) ) ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
.

Definition p084_solve_entail_wit_4 := 
forall (N_pre: Z) (sum: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (x: Z) ,
  “ (x <= 0) ” 
  &&  “ (x >= 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
.

Definition p084_solve_entail_wit_5 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (sum = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 1)) -> ((Znth (k) ((cons (48) (nil))) (0)) <> 0)) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ ((Zlength ((cons (48) (nil)))) = 1) ” 
  &&  “ (problem_84_spec N_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full retval 2 (cons (48) ((cons (0) (nil)))) )
.

Definition p084_solve_entail_wit_6 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) ,
  “ (sum <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (sum = sum) ” 
  &&  “ (sum = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= sum) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + sum ) <= sum) ” 
  &&  “ ((sum = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state sum sum bits ) ”
  &&  emp
.

Definition p084_solve_entail_wit_7 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ ((t ÷ 2 ) >= 0) ” 
  &&  “ ((bits + 1 ) >= 0) ” 
  &&  “ (((bits + 1 ) + (t ÷ 2 ) ) <= orig) ” 
  &&  “ (((t ÷ 2 ) = 0) -> ((bits + 1 ) > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig (t ÷ 2 ) (bits + 1 ) ) ”
  &&  emp
.

Definition p084_solve_entail_wit_8 := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  (CharArray.undef_full retval (bits + 1 ) )
|--
  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (bits <= 10000) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (bits + 1 )) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 bits ) ”
  &&  (CharArray.full retval 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg retval 0 (bits + 1 ) )
.

Definition p084_solve_entail_wit_9 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
.

Definition p084_solve_entail_wit_10 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (i > total) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p084_solve_entail_wit_11 := 
forall (N_pre: Z) (out_l_2: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l_2 ) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((bits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) ((app (out_l_2) ((cons (0) (nil)))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= (num ÷ 2 )) ” 
  &&  “ ((num ÷ 2 ) <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ ((bits - 1 ) >= 0) ” 
  &&  “ ((bits - 1 ) <= total) ” 
  &&  “ (((num ÷ 2 ) > 0) -> ((bits - 1 ) > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig (num ÷ 2 ) (bits - 1 ) out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p084_solve_entail_wit_12 := 
forall (N_pre: Z) (out_l_2: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l_2 ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_spec N_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < total)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = total) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p084_solve_return_wit_1 := 
forall (N_pre: Z) (out_l_2: (@list Z)) (x: Z) (orig: Z) (sum: Z) (t: Z) (bits: Z) (num: Z) (i: Z) (total: Z) (out: Z) ,
  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_spec N_pre out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l_2) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l_2)) = total) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p084_solve_return_wit_2 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (out_zero: Z) (sum: Z) ,
  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (out_zero <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (sum = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 1)) -> ((Znth (k_2) ((cons (48) (nil))) (0)) <> 0)) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ ((Zlength ((cons (48) (nil)))) = 1) ” 
  &&  “ (problem_84_spec N_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full out_zero 2 (cons (48) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full out_zero (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p084_solve_return_wit_3 := 
forall (N_pre: Z) (out_zero: Z) ,
  “ (problem_84_pre N_pre ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 1)) -> ((Znth (k_2) ((cons (48) (nil))) (0)) <> 0)) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ ((Zlength ((cons (48) (nil)))) = 1) ” 
  &&  “ (problem_84_spec N_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full out_zero 2 (cons (48) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_84_spec N_pre out_l ) ”
  &&  (CharArray.full out_zero (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p084_solve_partial_solve_wit_1_pure := 
forall (N_pre: Z) ,
  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
|--
  “ (2 > 0) ”
.

Definition p084_solve_partial_solve_wit_1_aux := 
forall (N_pre: Z) ,
  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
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
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
.

Definition p084_solve_partial_solve_wit_3 := 
forall (N_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (N_pre = 0) ” 
  &&  “ (0 <= N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p084_solve_partial_solve_wit_4_pure := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) ,
  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
  **  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (2 > 0) ”
.

Definition p084_solve_partial_solve_wit_4_aux := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) ,
  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
|--
  “ (2 > 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_4 := p084_solve_partial_solve_wit_4_pure -> p084_solve_partial_solve_wit_4_aux.

Definition p084_solve_partial_solve_wit_5 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
.

Definition p084_solve_partial_solve_wit_6 := 
forall (N_pre: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (sum: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (sum >= 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (problem_84_pre N_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p084_solve_partial_solve_wit_7_pure := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  ((( &( "N" ) )) # Int  |-> N_pre)
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "total" ) )) # Int  |-> bits)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((bits + 1 ) > 0) ”
.

Definition p084_solve_partial_solve_wit_7_aux := 
forall (N_pre: Z) (out: Z) (i: Z) (total: Z) (bits: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  emp
|--
  “ ((bits + 1 ) > 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t >= 0) ” 
  &&  “ (bits >= 0) ” 
  &&  “ ((bits + t ) <= orig) ” 
  &&  “ ((t = 0) -> (bits > 0)) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig t bits ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_7 := p084_solve_partial_solve_wit_7_pure -> p084_solve_partial_solve_wit_7_aux.

Definition p084_solve_partial_solve_wit_8 := 
forall (N_pre: Z) (out: Z) (i: Z) (bits: Z) (total: Z) (t: Z) (orig: Z) (sum: Z) (num: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = bits) ” 
  &&  “ (1 <= bits) ” 
  &&  “ (bits <= orig) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p084_solve_partial_solve_wit_9 := 
forall (N_pre: Z) (out_l: (@list Z)) (out: Z) (bits: Z) (total: Z) (i: Z) (num: Z) (t: Z) (sum: Z) (orig: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (sum > 0) ” 
  &&  “ (sum <= 10000) ” 
  &&  “ (1 <= orig) ” 
  &&  “ (orig <= 10000) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= orig) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (bits >= 0) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((num > 0) -> (bits > 0)) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total <= orig) ” 
  &&  “ (total <= 10000) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (binary_count_state orig 0 total ) ” 
  &&  “ (binary_fill_full_state orig num bits out_l ) ”
  &&  (((out + ((bits - 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out (bits - 1 ) 0 (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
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
Axiom proof_of_p084_solve_entail_wit_12 : p084_solve_entail_wit_12.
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
