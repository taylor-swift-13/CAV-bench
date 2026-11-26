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

(*----- Function p075_is_multiply_prime -----*)

Definition p075_is_multiply_prime_safety_wit_1 := 
forall (a_pre: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= 1000000000)) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_safety_wit_2 := 
forall (a_pre: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= 1000000000)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p075_is_multiply_prime_safety_wit_3 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (0 <= a)) (PreH2 : ((num + a ) <= a_pre)) (PreH3 : (0 <= num)) (PreH4 : (num <= a_pre)) (PreH5 : (0 <= a_pre)) (PreH6 : (a_pre <= 1000000000)) (PreH7 : (2 <= i)) (PreH8 : (i <= 31623)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p075_is_multiply_prime_safety_wit_4 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (0 <= a)) (PreH2 : ((num + a ) <= a_pre)) (PreH3 : (0 <= num)) (PreH4 : (num <= a_pre)) (PreH5 : (0 <= a_pre)) (PreH6 : (a_pre <= 1000000000)) (PreH7 : (2 <= i)) (PreH8 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((a <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p075_is_multiply_prime_safety_wit_5 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (0 <= a)) (PreH2 : ((num + a ) <= a_pre)) (PreH3 : (0 <= num)) (PreH4 : (num <= a_pre)) (PreH5 : (0 <= a_pre)) (PreH6 : (a_pre <= 1000000000)) (PreH7 : (2 <= i)) (PreH8 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_safety_wit_6 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((a <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p075_is_multiply_prime_safety_wit_7 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p075_is_multiply_prime_safety_wit_8 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p075_is_multiply_prime_safety_wit_9 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (0 <= a)) (PreH3 : ((num + a ) <= a_pre)) (PreH4 : (0 <= num)) (PreH5 : (num <= a_pre)) (PreH6 : (0 <= a_pre)) (PreH7 : (a_pre <= 1000000000)) (PreH8 : (2 <= i)) (PreH9 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p075_is_multiply_prime_safety_wit_10 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p075_is_multiply_prime_safety_wit_11 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : ((i * i ) > a)) (PreH2 : (0 <= a)) (PreH3 : ((num + a ) <= a_pre)) (PreH4 : (0 <= num)) (PreH5 : (num <= a_pre)) (PreH6 : (0 <= a_pre)) (PreH7 : (a_pre <= 1000000000)) (PreH8 : (2 <= i)) (PreH9 : (i <= 31623)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p075_is_multiply_prime_safety_wit_12 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31623)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p075_is_multiply_prime_safety_wit_13 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31623)) ,
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_entail_wit_1 := 
forall (a_pre: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= 1000000000)) ,
  TT && emp 
|--
  “ (0 <= a_pre) ” 
  &&  “ ((0 + a_pre ) <= a_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 1000000000) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 31623) ”
  &&  emp
.

Definition p075_is_multiply_prime_entail_wit_2 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : ((i * i ) <= a)) (PreH2 : (0 <= a)) (PreH3 : ((num + a ) <= a_pre)) (PreH4 : (0 <= num)) (PreH5 : (num <= a_pre)) (PreH6 : (0 <= a_pre)) (PreH7 : (a_pre <= 1000000000)) (PreH8 : (2 <= i)) (PreH9 : (i <= 31623)) ,
  TT && emp 
|--
  “ (0 <= a) ” 
  &&  “ ((num + a ) <= a_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= a_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 1000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 31622) ”
  &&  emp
.

Definition p075_is_multiply_prime_entail_wit_3 := 
(
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  TT && emp 
|--
  “ (0 <= (a ÷ i )) ” 
  &&  “ (((num + 1 ) + (a ÷ i ) ) <= a_pre) ” 
  &&  “ (0 <= (num + 1 )) ” 
  &&  “ ((num + 1 ) <= a_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 1000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 31622) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  TT && emp 
|--
  “ (((num + 1 ) + (a ÷ i ) ) <= a_pre) ” 
  &&  “ (0 <= (a ÷ i )) ”
  &&  emp
).

Definition p075_is_multiply_prime_entail_wit_3_split_goal_1 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  (((num + 1 ) + (a ÷ i ) ) <= a_pre)
.

Definition p075_is_multiply_prime_entail_wit_3_split_goal_2 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  (0 <= (a ÷ i ))
.

Definition p075_is_multiply_prime_entail_wit_4_1 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (0 <= a)) (PreH3 : ((num + a ) <= a_pre)) (PreH4 : (0 <= num)) (PreH5 : (num <= a_pre)) (PreH6 : (0 <= a_pre)) (PreH7 : (a_pre <= 1000000000)) (PreH8 : (2 <= i)) (PreH9 : (i <= 31622)) ,
  TT && emp 
|--
  “ (0 <= a) ” 
  &&  “ ((num + a ) <= a_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= a_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 1000000000) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 31623) ”
  &&  emp
.

Definition p075_is_multiply_prime_entail_wit_4_2 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31622)) ,
  TT && emp 
|--
  “ (0 <= a) ” 
  &&  “ ((num + a ) <= a_pre) ” 
  &&  “ (0 <= num) ” 
  &&  “ (num <= a_pre) ” 
  &&  “ (0 <= a_pre) ” 
  &&  “ (a_pre <= 1000000000) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 31623) ”
  &&  emp
.

Definition p075_is_multiply_prime_return_wit_1 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31623)) ,
  TT && emp 
|--
  “ (0 = 0) ”
  &&  emp
.

Definition p075_is_multiply_prime_return_wit_2 := 
forall (a_pre: Z) (i: Z) (num: Z) (a: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (0 <= a)) (PreH4 : ((num + a ) <= a_pre)) (PreH5 : (0 <= num)) (PreH6 : (num <= a_pre)) (PreH7 : (0 <= a_pre)) (PreH8 : (a_pre <= 1000000000)) (PreH9 : (2 <= i)) (PreH10 : (i <= 31623)) ,
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p075_is_multiply_prime_safety_wit_1 : p075_is_multiply_prime_safety_wit_1.
Axiom proof_of_p075_is_multiply_prime_safety_wit_2 : p075_is_multiply_prime_safety_wit_2.
Axiom proof_of_p075_is_multiply_prime_safety_wit_3 : p075_is_multiply_prime_safety_wit_3.
Axiom proof_of_p075_is_multiply_prime_safety_wit_4 : p075_is_multiply_prime_safety_wit_4.
Axiom proof_of_p075_is_multiply_prime_safety_wit_5 : p075_is_multiply_prime_safety_wit_5.
Axiom proof_of_p075_is_multiply_prime_safety_wit_6 : p075_is_multiply_prime_safety_wit_6.
Axiom proof_of_p075_is_multiply_prime_safety_wit_7 : p075_is_multiply_prime_safety_wit_7.
Axiom proof_of_p075_is_multiply_prime_safety_wit_8 : p075_is_multiply_prime_safety_wit_8.
Axiom proof_of_p075_is_multiply_prime_safety_wit_9 : p075_is_multiply_prime_safety_wit_9.
Axiom proof_of_p075_is_multiply_prime_safety_wit_10 : p075_is_multiply_prime_safety_wit_10.
Axiom proof_of_p075_is_multiply_prime_safety_wit_11 : p075_is_multiply_prime_safety_wit_11.
Axiom proof_of_p075_is_multiply_prime_safety_wit_12 : p075_is_multiply_prime_safety_wit_12.
Axiom proof_of_p075_is_multiply_prime_safety_wit_13 : p075_is_multiply_prime_safety_wit_13.
Axiom proof_of_p075_is_multiply_prime_entail_wit_1 : p075_is_multiply_prime_entail_wit_1.
Axiom proof_of_p075_is_multiply_prime_entail_wit_2 : p075_is_multiply_prime_entail_wit_2.
Axiom proof_of_p075_is_multiply_prime_entail_wit_3 : p075_is_multiply_prime_entail_wit_3.
Axiom proof_of_p075_is_multiply_prime_entail_wit_4_1 : p075_is_multiply_prime_entail_wit_4_1.
Axiom proof_of_p075_is_multiply_prime_entail_wit_4_2 : p075_is_multiply_prime_entail_wit_4_2.
Axiom proof_of_p075_is_multiply_prime_return_wit_1 : p075_is_multiply_prime_return_wit_1.
Axiom proof_of_p075_is_multiply_prime_return_wit_2 : p075_is_multiply_prime_return_wit_2.

End VC_Correct.
