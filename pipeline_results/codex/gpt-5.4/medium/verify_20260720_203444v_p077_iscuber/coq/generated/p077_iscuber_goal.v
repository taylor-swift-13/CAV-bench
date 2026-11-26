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
Local Open Scope sac.

(*----- Function p077_iscuber -----*)

Definition p077_iscuber_safety_wit_1 := 
forall (a_pre: Z) (PreH1 : (INT_MIN <= a_pre)) (PreH2 : (a_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_2 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 0)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_3 := 
forall (a_pre: Z) (i: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i <= 1291)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1290 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1290) ”
.

Definition p077_iscuber_safety_wit_4 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i <= 1290)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_5 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i <= 1290)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_6 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) = a_pre)) (PreH2 : (i <= 1290)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1291)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "cube" ) )) # Int  |-> ((i * i ) * i ))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_7 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) > a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "cube" ) )) # Int  |-> ((i * i ) * i ))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_8 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <= a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_safety_wit_9 := 
forall (a_pre: Z) (PreH1 : (a_pre < 0)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_10 := 
forall (a_pre: Z) (i: Z) (PreH1 : (INT_MIN <= a_pre)) (PreH2 : (a_pre < 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= 1291)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1290 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1290) ”
.

Definition p077_iscuber_safety_wit_11 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i <= 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <> (INT_MIN)) ”
.

Definition p077_iscuber_safety_wit_12 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i <= 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i * i ) * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i * i ) * i )) ”
.

Definition p077_iscuber_safety_wit_13 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i <= 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "cube" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p077_iscuber_safety_wit_14 := 
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) = a_pre)) (PreH2 : (i <= 1290)) (PreH3 : (INT_MIN <= a_pre)) (PreH4 : (a_pre < 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1291)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "cube" ) )) # Int  |-> (-((i * i ) * i )))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p077_iscuber_safety_wit_15 := 
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) < a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "cube" ) )) # Int  |-> (-((i * i ) * i )))
  **  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_16 := 
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) >= a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p077_iscuber_safety_wit_17 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_safety_wit_18 := 
forall (a_pre: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p077_iscuber_entail_wit_1 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 0)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1291) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (a_pre <> ((k * k ) * k ))) ”
  &&  emp
.

Definition p077_iscuber_entail_wit_2 := 
(
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <= a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  TT && emp 
|--
  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 1291) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (a_pre <> ((k * k ) * k ))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <= a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  TT && emp 
|--
  “ ((a_pre <> ((0 * 0 ) * 0 )) /\ (a_pre <> ((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ))) ”
  &&  emp
).

Definition p077_iscuber_entail_wit_2_split_goal_1 := 
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) <= a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> ((k * k ) * k )))) ,
  ((a_pre <> ((0 * 0 ) * 0 )) /\ (a_pre <> ((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) )))
.

Definition p077_iscuber_entail_wit_3 := 
forall (a_pre: Z) (PreH1 : (a_pre < 0)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (INT_MIN <= a_pre) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1291) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (a_pre <> (-((k * k ) * k )))) ”
  &&  emp
.

Definition p077_iscuber_entail_wit_4 := 
(
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) >= a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  TT && emp 
|--
  “ (INT_MIN <= a_pre) ” 
  &&  “ (a_pre < 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 1291) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (a_pre <> (-((k * k ) * k )))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) >= a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  TT && emp 
|--
  “ ((a_pre <> (-((0 * 0 ) * 0 ))) /\ (a_pre <> (-((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) )))) ”
  &&  emp
).

Definition p077_iscuber_entail_wit_4_split_goal_1 := 
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) >= a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (a_pre <> (-((k * k ) * k ))))) ,
  ((a_pre <> (-((0 * 0 ) * 0 ))) /\ (a_pre <> (-((((i + 1 ) - 1 ) * ((i + 1 ) - 1 ) ) * ((i + 1 ) - 1 ) ))))
.

Definition p077_iscuber_return_wit_1 := 
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  TT && emp 
|--
  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  ~(exists (k: Z) , (a_pre = ((k * k ) * k )))
.

Definition p077_iscuber_return_wit_2 := 
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  TT && emp 
|--
  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_2_split_goal_1 := 
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (i > 1290)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre < 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= 1291)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  ~(exists (k: Z) , (a_pre = ((k * k ) * k )))
.

Definition p077_iscuber_return_wit_3 := 
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) < a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) < a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  TT && emp 
|--
  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_3_split_goal_1 := 
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) < a_pre)) (PreH2 : ((-((i * i ) * i )) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (INT_MIN <= a_pre)) (PreH5 : (a_pre < 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  ~(exists (k: Z) , (a_pre = ((k * k ) * k )))
.

Definition p077_iscuber_return_wit_4 := 
(
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) = a_pre)) (PreH2 : (i <= 1290)) (PreH3 : (INT_MIN <= a_pre)) (PreH4 : (a_pre < 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1291)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  TT && emp 
|--
  EX (k_2: Z) ,
  “ (1 = 1) ” 
  &&  “ (a_pre = ((k_2 * k_2 ) * k_2 )) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (PreH1 : ((-((i * i ) * i )) = a_pre)) (PreH2 : (i <= 1290)) (PreH3 : (INT_MIN <= a_pre)) (PreH4 : (a_pre < 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1291)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> (-((k_3 * k_3 ) * k_3 ))))) ,
  TT && emp 
|--
  EX (k_2: Z) ,
  “ (a_pre = ((k_2 * k_2 ) * k_2 )) ”
  &&  emp
).

Definition p077_iscuber_return_wit_5 := 
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (((i * i ) * i ) > a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
) \/
(
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (((i * i ) * i ) > a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  TT && emp 
|--
  “ ~(exists (k: Z) , (a_pre = ((k * k ) * k ))) ”
  &&  emp
).

Definition p077_iscuber_return_wit_5_split_goal_1 := 
forall (a_pre: Z) (k: Z) (i: Z) (PreH1 : (((i * i ) * i ) > a_pre)) (PreH2 : (((i * i ) * i ) <> a_pre)) (PreH3 : (i <= 1290)) (PreH4 : (0 <= a_pre)) (PreH5 : (a_pre <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 1291)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  ~(exists (k: Z) , (a_pre = ((k * k ) * k )))
.

Definition p077_iscuber_return_wit_6 := 
(
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) = a_pre)) (PreH2 : (i <= 1290)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1291)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  TT && emp 
|--
  EX (k_2: Z) ,
  “ (1 = 1) ” 
  &&  “ (a_pre = ((k_2 * k_2 ) * k_2 )) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (PreH1 : (((i * i ) * i ) = a_pre)) (PreH2 : (i <= 1290)) (PreH3 : (0 <= a_pre)) (PreH4 : (a_pre <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= 1291)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> (a_pre <> ((k_3 * k_3 ) * k_3 )))) ,
  TT && emp 
|--
  EX (k_2: Z) ,
  “ (a_pre = ((k_2 * k_2 ) * k_2 )) ”
  &&  emp
).

Module Type VC_Correct.


Axiom proof_of_p077_iscuber_safety_wit_1 : p077_iscuber_safety_wit_1.
Axiom proof_of_p077_iscuber_safety_wit_2 : p077_iscuber_safety_wit_2.
Axiom proof_of_p077_iscuber_safety_wit_3 : p077_iscuber_safety_wit_3.
Axiom proof_of_p077_iscuber_safety_wit_4 : p077_iscuber_safety_wit_4.
Axiom proof_of_p077_iscuber_safety_wit_5 : p077_iscuber_safety_wit_5.
Axiom proof_of_p077_iscuber_safety_wit_6 : p077_iscuber_safety_wit_6.
Axiom proof_of_p077_iscuber_safety_wit_7 : p077_iscuber_safety_wit_7.
Axiom proof_of_p077_iscuber_safety_wit_8 : p077_iscuber_safety_wit_8.
Axiom proof_of_p077_iscuber_safety_wit_9 : p077_iscuber_safety_wit_9.
Axiom proof_of_p077_iscuber_safety_wit_10 : p077_iscuber_safety_wit_10.
Axiom proof_of_p077_iscuber_safety_wit_11 : p077_iscuber_safety_wit_11.
Axiom proof_of_p077_iscuber_safety_wit_12 : p077_iscuber_safety_wit_12.
Axiom proof_of_p077_iscuber_safety_wit_13 : p077_iscuber_safety_wit_13.
Axiom proof_of_p077_iscuber_safety_wit_14 : p077_iscuber_safety_wit_14.
Axiom proof_of_p077_iscuber_safety_wit_15 : p077_iscuber_safety_wit_15.
Axiom proof_of_p077_iscuber_safety_wit_16 : p077_iscuber_safety_wit_16.
Axiom proof_of_p077_iscuber_safety_wit_17 : p077_iscuber_safety_wit_17.
Axiom proof_of_p077_iscuber_safety_wit_18 : p077_iscuber_safety_wit_18.
Axiom proof_of_p077_iscuber_entail_wit_1 : p077_iscuber_entail_wit_1.
Axiom proof_of_p077_iscuber_entail_wit_2 : p077_iscuber_entail_wit_2.
Axiom proof_of_p077_iscuber_entail_wit_3 : p077_iscuber_entail_wit_3.
Axiom proof_of_p077_iscuber_entail_wit_4 : p077_iscuber_entail_wit_4.
Axiom proof_of_p077_iscuber_return_wit_1 : p077_iscuber_return_wit_1.
Axiom proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Axiom proof_of_p077_iscuber_return_wit_3 : p077_iscuber_return_wit_3.
Axiom proof_of_p077_iscuber_return_wit_4 : p077_iscuber_return_wit_4.
Axiom proof_of_p077_iscuber_return_wit_5 : p077_iscuber_return_wit_5.
Axiom proof_of_p077_iscuber_return_wit_6 : p077_iscuber_return_wit_6.

End VC_Correct.
