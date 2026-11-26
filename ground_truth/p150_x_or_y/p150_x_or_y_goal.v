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
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (INT_MIN <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (INT_MIN <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p150_x_or_y_safety_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (INT_MIN <= x_pre)) (PreH4 : (x_pre <= INT_MAX)) (PreH5 : (INT_MIN <= y_pre)) (PreH6 : (y_pre <= INT_MAX)) ,
  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p150_x_or_y_safety_wit_3 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (PreH1 : (n_pre < 2)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (INT_MIN <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (INT_MIN <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ False ”
.

Definition p150_x_or_y_safety_wit_4 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (PreH1 : (n_pre >= 2)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (INT_MIN <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (INT_MIN <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p150_x_or_y_safety_wit_5 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= n_pre)) (PreH3 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH4 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH5 : (n_pre >= 2)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= INT_MAX)) (PreH8 : (INT_MIN <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (INT_MIN <= y_pre)) (PreH11 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_6 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i <= (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p150_x_or_y_safety_wit_7 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i <= (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p150_x_or_y_safety_wit_8 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p150_x_or_y_safety_wit_9 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p150_x_or_y_safety_wit_9_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p150_x_or_y_safety_wit_9_split_goal_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p150_x_or_y_safety_wit_10 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p150_x_or_y_safety_wit_10_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p150_x_or_y_safety_wit_10_split_goal_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "y" ) )) # Int  |-> y_pre)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p150_x_or_y_entail_wit_1 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (PreH1 : (n_pre >= 2)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (INT_MIN <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (INT_MIN <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ ((1 <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < 2)) -> ((n_pre % ( k ) ) <> 0))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < 2)) /\ ((n_pre % ( k_2 ) ) = 0))) ” 
  &&  “ (n_pre >= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (PreH1 : (n_pre >= 2)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (INT_MIN <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (INT_MIN <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((1 <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < 2)) -> ((n_pre % ( k ) ) <> 0))) ”
  &&  emp
).

Definition p150_x_or_y_entail_wit_1_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (PreH1 : (n_pre >= 2)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (INT_MIN <= x_pre)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (INT_MIN <= y_pre)) (PreH7 : (y_pre <= INT_MAX)) ,
  ((1 <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < 2)) -> ((n_pre % ( k ) ) <> 0)))
.

Definition p150_x_or_y_entail_wit_2_1 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((0 <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < (i + 1 ))) -> ((n_pre % ( k ) ) <> 0))) ” 
  &&  “ ((0 = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((n_pre % ( k_2 ) ) = 0))) ” 
  &&  “ (n_pre >= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((n_pre % ( k_2 ) ) = 0))) ” 
  &&  “ ((i + 1 ) <= n_pre) ”
  &&  emp
).

Definition p150_x_or_y_entail_wit_2_1_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((0 = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((n_pre % ( k_2 ) ) = 0)))
.

Definition p150_x_or_y_entail_wit_2_1_split_goal_2 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((i + 1 ) <= n_pre)
.

Definition p150_x_or_y_entail_wit_2_2 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < (i + 1 ))) -> ((n_pre % ( k ) ) <> 0))) ” 
  &&  “ ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((n_pre % ( k_2 ) ) = 0))) ” 
  &&  “ (n_pre >= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (INT_MIN <= y_pre) ” 
  &&  “ (y_pre <= INT_MAX) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((i + 1 ) <= n_pre) ”
  &&  emp
).

Definition p150_x_or_y_entail_wit_2_2_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH6 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH7 : (n_pre >= 2)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : (INT_MIN <= x_pre)) (PreH11 : (x_pre <= INT_MAX)) (PreH12 : (INT_MIN <= y_pre)) (PreH13 : (y_pre <= INT_MAX)) ,
  ((i + 1 ) <= n_pre)
.

Definition p150_x_or_y_return_wit_1 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) (PreH13 : (isp = 0)) ,
  TT && emp 
|--
  “ (problem_150_spec n_pre x_pre y_pre y_pre ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) (PreH13 : (isp = 0)) ,
  TT && emp 
|--
  “ (problem_150_spec n_pre x_pre y_pre y_pre ) ”
  &&  emp
).

Definition p150_x_or_y_return_wit_1_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) (PreH13 : (isp = 0)) ,
  (problem_150_spec n_pre x_pre y_pre y_pre )
.

Definition p150_x_or_y_return_wit_2 := 
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) (PreH13 : (isp <> 0)) ,
  TT && emp 
|--
  “ (problem_150_spec n_pre x_pre y_pre x_pre ) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) (PreH13 : (isp <> 0)) ,
  TT && emp 
|--
  “ (problem_150_spec n_pre x_pre y_pre x_pre ) ”
  &&  emp
).

Definition p150_x_or_y_return_wit_2_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (n_pre: Z) (k_2: Z) (isp: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((isp <> 0) -> forall (k: Z) , (((2 <= k) /\ (k < i)) -> ((n_pre % ( k ) ) <> 0)))) (PreH5 : ((isp = 0) -> exists (k_2: Z) , (((2 <= k_2) /\ (k_2 < i)) /\ ((n_pre % ( k_2 ) ) = 0)))) (PreH6 : (n_pre >= 2)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= INT_MAX)) (PreH9 : (INT_MIN <= x_pre)) (PreH10 : (x_pre <= INT_MAX)) (PreH11 : (INT_MIN <= y_pre)) (PreH12 : (y_pre <= INT_MAX)) (PreH13 : (isp <> 0)) ,
  (problem_150_spec n_pre x_pre y_pre x_pre )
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
Axiom proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Axiom proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Axiom proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Axiom proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Axiom proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.

End VC_Correct.
