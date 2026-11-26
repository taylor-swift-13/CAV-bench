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
Require Import p084_solve.
Require Import binary_digits_lib.
Require Import base_conversion_lib.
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
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0: Z) ,
  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_16 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0: Z) ,
  “ (x > 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((sum + (x % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (x % ( 10 ) ) )) ”
.

Definition p084_solve_safety_wit_17 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0: Z) ,
  “ (x > 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_18 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0: Z) ,
  “ (x > 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_19 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0: Z) ,
  “ (x > 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((x <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p084_solve_safety_wit_20 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0: Z) ,
  “ (x > 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (x % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p084_solve_safety_wit_21 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_22 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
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
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_23 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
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
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_24 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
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
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_25 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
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
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_26 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out_zero" ) )) # Ptr  |-> retval)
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
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_27 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_28 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((bits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits + 1 )) ”
.

Definition p084_solve_safety_wit_29 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_30 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_31 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "bits" ) )) # Int  |-> (bits + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_32 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((total + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + 1 )) ”
.

Definition p084_solve_safety_wit_33 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_34 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_35 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (bits: Z) (total: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_36 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (bits: Z) (total: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p084_solve_safety_wit_37 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p084_solve_safety_wit_38 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((bits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bits - 1 )) ”
.

Definition p084_solve_safety_wit_39 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p084_solve_safety_wit_40 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((48 + (num % ( 2 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (num % ( 2 ) ) )) ”
.

Definition p084_solve_safety_wit_41 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_42 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p084_solve_safety_wit_43 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) out_full )
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p084_solve_safety_wit_44 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((bits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) (out_full)) )
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((num <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p084_solve_safety_wit_45 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((bits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) (out_full)) )
  **  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> (bits - 1 ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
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
  “ (problem_84_spec N_pre (cons (48) (nil)) ) ”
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
  “ (N_pre = N_pre) ” 
  &&  “ (N_pre = N_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N_pre ) ” 
  &&  “ (decimal_sum_state N_pre N_pre 0 ) ”
  &&  emp
.

Definition p084_solve_entail_wit_3 := 
forall (N_pre: Z) (origN: Z) (N: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) ,
  “ (origN = N) ” 
  &&  “ (x = N) ” 
  &&  “ (sum = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N) ” 
  &&  “ (N <= 10000) ” 
  &&  “ (problem_84_pre N ) ” 
  &&  “ (decimal_sum_state origN x sum ) ”
  &&  ((( &( "origN" ) )) # Int  |-> origN)
|--
  EX (origN0: Z) ,
  “ (N_pre = origN0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
.

Definition p084_solve_entail_wit_4 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0_2: Z) ,
  “ (x > 0) ” 
  &&  “ (N_pre = origN0_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  EX (origN0: Z) ,
  “ (N_pre = origN0) ” 
  &&  “ (0 <= (x ÷ 10 )) ” 
  &&  “ (0 <= (sum + (x % ( 10 ) ) )) ” 
  &&  “ (decimal_sum_state N_pre (x ÷ 10 ) (sum + (x % ( 10 ) ) ) ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_5 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum: Z) (x: Z) (origN0_2: Z) ,
  “ (x <= 0) ” 
  &&  “ (N_pre = origN0_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (decimal_sum_state N_pre x sum ) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  EX (origN0: Z) ,
  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_6 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (x = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (problem_84_spec N (cons (48) (nil)) ) ”
  &&  (CharArray.full retval 2 (cons (48) ((cons (0) (nil)))) )
.

Definition p084_solve_entail_wit_7 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (sum <> 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < sum) ” 
  &&  “ (sum = sum) ” 
  &&  “ (sum = sum) ” 
  &&  “ (sum = sum) ” 
  &&  “ (bits = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state sum sum bits ) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_8 := 
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (t: Z) (bits: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < sum) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = num) ” 
  &&  “ (bits = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (binary_count_state sum t bits ) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < sum) ” 
  &&  “ (num = sum) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_9 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (t > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 (t ÷ 2 ) (bits + 1 ) ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_10 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (total: Z) (t: Z) (bits: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (t <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 t bits ) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 bits ) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_11 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 bits ) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 bits ) ” 
  &&  “ (bits = bits) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (bits > 0) ” 
  &&  “ (bits < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_entail_wit_12 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_full retval (total + 1 ) )
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_full retval (total + 1 ) )
.

Definition p084_solve_entail_wit_13 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_full out (total + 1 ) )
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg out 0 (total + 1 ) )
.

Definition p084_solve_entail_wit_14 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (bits: Z) (total: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
.

Definition p084_solve_entail_wit_15 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (bits: Z) (total: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (i > total) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) (repeat_Z (0) ((total + 1 ))) )
.

Definition p084_solve_entail_wit_16 := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) (repeat_Z (0) ((total + 1 ))) )
|--
  EX (out_full: (@list Z))  (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (num = sum0) ” 
  &&  “ (bits = total) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full )
.

Definition p084_solve_entail_wit_17 := 
forall (N_pre: Z) (sum0: Z) (out_l_2: (@list Z)) (out_full_2: (@list Z)) (x: Z) (total: Z) (num: Z) (bits: Z) (orig: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (num = sum0) ” 
  &&  “ (bits = total) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (out_full_2 = (app (out_l_2) ((cons (0) (nil))))) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full_2 )
|--
  EX (out_full: (@list Z))  (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full )
.

Definition p084_solve_entail_wit_18 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full_2: (@list Z)) (num: Z) (bits: Z) (out_l_2: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (out_full_2 = (app (out_l_2) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth ((bits - 1 )) ((signed_last_nbits ((48 + (num % ( 2 ) ) )) (8))) (out_full_2)) )
|--
  EX (out_full: (@list Z))  (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 (num ÷ 2 ) (bits - 1 ) out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= (bits - 1 )) ” 
  &&  “ ((bits - 1 ) <= total) ” 
  &&  “ ((0 < (num ÷ 2 )) -> (0 < (bits - 1 ))) ” 
  &&  “ (orig = (num ÷ 2 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full )
.

Definition p084_solve_entail_wit_19 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full_2: (@list Z)) (num: Z) (bits: Z) (out_l_2: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num <= 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (out_full_2 = (app (out_l_2) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full_2 )
|--
  EX (out_full: (@list Z))  (out_l: (@list Z)) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 0 0 out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (orig = sum0) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (problem_84_spec N out_l ) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full )
.

Definition p084_solve_return_wit_1 := 
forall (N_pre: Z) (out_l_2: (@list Z)) (out_full: (@list Z)) (x: Z) (sum: Z) (total: Z) (num: Z) (bits: Z) (orig: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 < sum) ” 
  &&  “ (binary_count_state sum 0 total ) ” 
  &&  “ (binary_fill_full_state sum 0 0 out_l_2 ) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (out_full = (app (out_l_2) ((cons (0) (nil))))) ” 
  &&  “ (num = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (orig = sum) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (problem_84_spec N out_l_2 ) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full )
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
forall (N_pre: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (out_zero: Z) ,
  “ (x = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (problem_84_spec N (cons (48) (nil)) ) ”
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
forall (N_pre: Z) (N: Z) (out_zero: Z) ,
  “ (problem_84_spec N (cons (48) (nil)) ) ”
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
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "out_zero" ) )) # Ptr  |->_)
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
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ (2 > 0) ”
.

Definition p084_solve_partial_solve_wit_4_aux := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) ,
  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ (2 > 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_4 := p084_solve_partial_solve_wit_4_pure -> p084_solve_partial_solve_wit_4_aux.

Definition p084_solve_partial_solve_wit_5 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
.

Definition p084_solve_partial_solve_wit_6 := 
forall (N_pre: Z) (origN0: Z) (x: Z) (sum: Z) (num: Z) (orig: Z) (bits: Z) (t: Z) (total: Z) (i: Z) (out: Z) (N: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (N_pre = origN0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum ) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (num = 0) ” 
  &&  “ (orig = 0) ” 
  &&  “ (bits = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p084_solve_partial_solve_wit_7_pure := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  ((( &( "origN" ) )) # Int  |-> N_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "orig" ) )) # Int  |-> orig)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "bits" ) )) # Int  |-> bits)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "N" ) )) # Int  |-> N)
|--
  “ ((total + 1 ) > 0) ”
.

Definition p084_solve_partial_solve_wit_7_aux := 
forall (N_pre: Z) (sum0: Z) (x: Z) (num: Z) (orig: Z) (total: Z) (bits: Z) (t: Z) (i: Z) (out: Z) (N: Z) ,
  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
|--
  “ ((total + 1 ) > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  emp
.

Definition p084_solve_partial_solve_wit_7 := p084_solve_partial_solve_wit_7_pure -> p084_solve_partial_solve_wit_7_aux.

Definition p084_solve_partial_solve_wit_8 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (bits: Z) (total: Z) (orig: Z) (num: Z) (sum0: Z) (x: Z) ,
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (num = sum0) ” 
  &&  “ (orig = num) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (bits = total) ” 
  &&  “ (t = 0) ” 
  &&  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p084_solve_partial_solve_wit_9 := 
forall (N_pre: Z) (N: Z) (out: Z) (i: Z) (t: Z) (orig: Z) (out_full: (@list Z)) (num: Z) (bits: Z) (out_l: (@list Z)) (total: Z) (sum0: Z) (x: Z) ,
  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (CharArray.full out (total + 1 ) out_full )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (num > 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (decimal_sum_value N_pre sum0 ) ” 
  &&  “ (0 < sum0) ” 
  &&  “ (binary_count_state sum0 0 total ) ” 
  &&  “ (binary_fill_full_state sum0 num bits out_l ) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_full = (app (out_l) ((cons (0) (nil))))) ” 
  &&  “ (0 <= bits) ” 
  &&  “ (bits <= total) ” 
  &&  “ ((0 < num) -> (0 < bits)) ” 
  &&  “ (orig = num) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < N_pre) ” 
  &&  “ (N_pre <= 10000) ” 
  &&  “ (problem_84_pre N ) ”
  &&  (((out + ((bits - 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out (bits - 1 ) 0 (total + 1 ) out_full )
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
Axiom proof_of_p084_solve_entail_wit_13 : p084_solve_entail_wit_13.
Axiom proof_of_p084_solve_entail_wit_14 : p084_solve_entail_wit_14.
Axiom proof_of_p084_solve_entail_wit_15 : p084_solve_entail_wit_15.
Axiom proof_of_p084_solve_entail_wit_16 : p084_solve_entail_wit_16.
Axiom proof_of_p084_solve_entail_wit_17 : p084_solve_entail_wit_17.
Axiom proof_of_p084_solve_entail_wit_18 : p084_solve_entail_wit_18.
Axiom proof_of_p084_solve_entail_wit_19 : p084_solve_entail_wit_19.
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
