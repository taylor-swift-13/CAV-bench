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
Require Import p150_x_or_y.
Local Open Scope sac.

(*----- Function p150_x_or_y -----*)

Definition p150_x_or_y_safety_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p150_x_or_y_safety_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p150_x_or_y_safety_wit_3 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) ,
  “ (n_pre < 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_4 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) ,
  “ (n_pre >= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p150_x_or_y_safety_wit_5 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_6 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_7 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_8 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_9 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_10 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_11 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_12 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_13 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_14 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_15 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p150_x_or_y_safety_wit_16 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p150_x_or_y_safety_wit_17 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) = 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p150_x_or_y_safety_wit_18 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) = 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p150_x_or_y_safety_wit_19 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) <> 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p150_x_or_y_safety_wit_20 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) <> 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p150_x_or_y_safety_wit_21 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) = 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p150_x_or_y_safety_wit_22 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) = 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p150_x_or_y_safety_wit_23 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ” 
  &&  “ (isp = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_24 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ” 
  &&  “ (isp <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
|--
  “ False ”
.

Definition p150_x_or_y_entail_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) ,
  “ (n_pre >= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  emp
|--
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= (n_pre + 1 )) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < 2)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= (n_pre + 1 )) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < 2) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
  ||
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= (n_pre + 1 )) ” 
  &&  “ (1 = 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < 2)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= (n_pre + 1 )) ” 
  &&  “ (1 = 0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < 2) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
.

Definition p150_x_or_y_entail_wit_2_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) = 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp
|--
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
  ||
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
.

Definition p150_x_or_y_entail_wit_2_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d_3: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) = 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_3) ” 
  &&  “ (d_3 < i) ” 
  &&  “ (d_3 <= (n_pre ÷ d_3 )) ” 
  &&  “ ((n_pre % ( d_3 ) ) = 0) ”
  &&  emp
|--
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
  ||
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
.

Definition p150_x_or_y_entail_wit_2_3 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d_3: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) <> 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_3) ” 
  &&  “ (d_3 < i) ” 
  &&  “ (d_3 <= (n_pre ÷ d_3 )) ” 
  &&  “ ((n_pre % ( d_3 ) ) = 0) ”
  &&  emp
|--
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
  ||
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
.

Definition p150_x_or_y_entail_wit_2_4 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ ((n_pre % ( i ) ) <> 0) ” 
  &&  “ (i <= (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp
|--
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
  ||
  (“ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp)
  ||
  (EX (d_2: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < (i + 1 )) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ”
  &&  emp)
.

Definition p150_x_or_y_entail_wit_3_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ((n_pre % ( d_2 ) ) <> 0)) ” 
  &&  “ (isp = 0) ”
  &&  emp
|--
  EX (d: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ” 
  &&  “ (isp = 0) ”
  &&  emp
.

Definition p150_x_or_y_entail_wit_3_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ” 
  &&  “ (isp = 0) ”
  &&  emp
|--
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ” 
  &&  “ (isp = 0) ”
  &&  emp
.

Definition p150_x_or_y_entail_wit_4_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ” 
  &&  “ (isp <> 0) ”
  &&  emp
|--
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ” 
  &&  “ (isp <> 0) ”
  &&  emp
.

Definition p150_x_or_y_entail_wit_4_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d_2: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d_2) ” 
  &&  “ (d_2 < i) ” 
  &&  “ (d_2 <= (n_pre ÷ d_2 )) ” 
  &&  “ ((n_pre % ( d_2 ) ) = 0) ” 
  &&  “ (isp <> 0) ”
  &&  emp
|--
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ” 
  &&  “ (isp <> 0) ”
  &&  emp
.

Definition p150_x_or_y_return_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (d: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 0) ” 
  &&  “ (isp = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < i) ” 
  &&  “ (d <= (n_pre ÷ d )) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ” 
  &&  “ (isp = 0) ”
  &&  emp
|--
  “ (problem_150_spec n_pre x_pre y_pre y_pre ) ”
  &&  emp
.

Definition p150_x_or_y_return_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (isp: Z) (i: Z) ,
  “ (i > (n_pre ÷ i )) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (isp = 1) ” 
  &&  “ (isp = 1) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0)) ” 
  &&  “ (isp <> 0) ”
  &&  emp
|--
  “ (problem_150_spec n_pre x_pre y_pre x_pre ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p150_x_or_y_safety_wit_1 : p150_x_or_y_safety_wit_1.
Axiom proof_of_p150_x_or_y_safety_wit_2 : p150_x_or_y_safety_wit_2.
Axiom proof_of_p150_x_or_y_safety_wit_3 : p150_x_or_y_safety_wit_3.
Axiom proof_of_p150_x_or_y_safety_wit_4 : p150_x_or_y_safety_wit_4.
Axiom proof_of_p150_x_or_y_safety_wit_5 : p150_x_or_y_safety_wit_5.
Axiom proof_of_p150_x_or_y_safety_wit_6 : p150_x_or_y_safety_wit_6.
Axiom proof_of_p150_x_or_y_safety_wit_7 : p150_x_or_y_safety_wit_7.
Axiom proof_of_p150_x_or_y_safety_wit_8 : p150_x_or_y_safety_wit_8.
Axiom proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Axiom proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Axiom proof_of_p150_x_or_y_safety_wit_11 : p150_x_or_y_safety_wit_11.
Axiom proof_of_p150_x_or_y_safety_wit_12 : p150_x_or_y_safety_wit_12.
Axiom proof_of_p150_x_or_y_safety_wit_13 : p150_x_or_y_safety_wit_13.
Axiom proof_of_p150_x_or_y_safety_wit_14 : p150_x_or_y_safety_wit_14.
Axiom proof_of_p150_x_or_y_safety_wit_15 : p150_x_or_y_safety_wit_15.
Axiom proof_of_p150_x_or_y_safety_wit_16 : p150_x_or_y_safety_wit_16.
Axiom proof_of_p150_x_or_y_safety_wit_17 : p150_x_or_y_safety_wit_17.
Axiom proof_of_p150_x_or_y_safety_wit_18 : p150_x_or_y_safety_wit_18.
Axiom proof_of_p150_x_or_y_safety_wit_19 : p150_x_or_y_safety_wit_19.
Axiom proof_of_p150_x_or_y_safety_wit_20 : p150_x_or_y_safety_wit_20.
Axiom proof_of_p150_x_or_y_safety_wit_21 : p150_x_or_y_safety_wit_21.
Axiom proof_of_p150_x_or_y_safety_wit_22 : p150_x_or_y_safety_wit_22.
Axiom proof_of_p150_x_or_y_safety_wit_23 : p150_x_or_y_safety_wit_23.
Axiom proof_of_p150_x_or_y_safety_wit_24 : p150_x_or_y_safety_wit_24.
Axiom proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Axiom proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Axiom proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Axiom proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Axiom proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Axiom proof_of_p150_x_or_y_entail_wit_3_1 : p150_x_or_y_entail_wit_3_1.
Axiom proof_of_p150_x_or_y_entail_wit_3_2 : p150_x_or_y_entail_wit_3_2.
Axiom proof_of_p150_x_or_y_entail_wit_4_1 : p150_x_or_y_entail_wit_4_1.
Axiom proof_of_p150_x_or_y_entail_wit_4_2 : p150_x_or_y_entail_wit_4_2.
Axiom proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Axiom proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.

End VC_Correct.
