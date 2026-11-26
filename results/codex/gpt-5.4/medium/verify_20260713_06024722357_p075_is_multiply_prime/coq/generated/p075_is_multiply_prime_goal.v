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
Require Import SimpleC.EE.CAV.verify_20260713_06024722357_p075_is_multiply_prime.p075_is_multiply_prime_lib.
Local Open Scope sac.

(*----- Function p075_is_multiply_prime -----*)

Definition p075_is_multiply_prime_safety_wit_1 := 
forall (a_pre: Z) (PreH1 : (0 <= a_pre)) (PreH2 : (a_pre <= 2147395600)) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p075_is_multiply_prime_safety_wit_2 := 
forall (a_pre: Z) (PreH1 : (a_pre < 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_safety_wit_3 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_safety_wit_4 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p075_is_multiply_prime_safety_wit_5 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : ~((HasFactorBetween a 2 i ))) (PreH8 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : ~((HasFactorBetween a 2 i ))) (PreH8 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
).

Definition p075_is_multiply_prime_safety_wit_5_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : ~((HasFactorBetween a 2 i ))) (PreH8 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ”
.

Definition p075_is_multiply_prime_safety_wit_5_split_goal_2 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : ~((HasFactorBetween a 2 i ))) (PreH8 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((INT_MIN) <= (i * i )) ”
.

Definition p075_is_multiply_prime_safety_wit_6 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : (a < i)) (PreH8 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : (a < i)) (PreH8 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
).

Definition p075_is_multiply_prime_safety_wit_6_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : (a < i)) (PreH8 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i * i ) <= INT_MAX) ”
.

Definition p075_is_multiply_prime_safety_wit_6_split_goal_2 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46341)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : (a < i)) (PreH8 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((INT_MIN) <= (i * i )) ”
.

Definition p075_is_multiply_prime_safety_wit_7 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((i * i ) <= a)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46341)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : (a < i)) (PreH9 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ False ”
.

Definition p075_is_multiply_prime_safety_wit_8 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46340)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : ~((HasFactorBetween a 2 i ))) (PreH8 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((a <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p075_is_multiply_prime_safety_wit_9 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= 46340)) (PreH3 : (2 <= a_pre)) (PreH4 : (a_pre <= 2147395600)) (PreH5 : (0 <= num)) (PreH6 : (ExtractedPrimeFactors a_pre a num )) (PreH7 : ~((HasFactorBetween a 2 i ))) (PreH8 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_safety_wit_10 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((a <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p075_is_multiply_prime_safety_wit_11 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
).

Definition p075_is_multiply_prime_safety_wit_11_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
|--
  “ ((num + 1 ) <= INT_MAX) ”
.

Definition p075_is_multiply_prime_safety_wit_11_split_goal_2 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
|--
  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition p075_is_multiply_prime_safety_wit_12 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p075_is_multiply_prime_safety_wit_13 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46340)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : ~((HasFactorBetween a 2 i ))) (PreH9 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p075_is_multiply_prime_safety_wit_14 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p075_is_multiply_prime_safety_wit_15 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((i * i ) > a)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46341)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : (a < i)) (PreH9 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p075_is_multiply_prime_safety_wit_16 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((i * i ) > a)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46341)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : ~((HasFactorBetween a 2 i ))) (PreH9 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p075_is_multiply_prime_safety_wit_17 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p075_is_multiply_prime_safety_wit_18 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p075_is_multiply_prime_safety_wit_19 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_safety_wit_20 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p075_is_multiply_prime_entail_wit_1 := 
(
forall (a_pre: Z) (PreH1 : (a_pre >= 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  TT && emp 
|--
  “ (2 <= 2) ” 
  &&  “ (2 <= 46341) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre <= 2147395600) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (ExtractedPrimeFactors a_pre a_pre 0 ) ” 
  &&  “ ~((HasFactorBetween a_pre 2 2 )) ” 
  &&  “ (2 <= a_pre) ”
  &&  emp
) \/
(
forall (a_pre: Z) (PreH1 : (a_pre >= 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  TT && emp 
|--
  “ ~((HasFactorBetween a_pre 2 2 )) ” 
  &&  “ (ExtractedPrimeFactors a_pre a_pre 0 ) ”
  &&  emp
).

Definition p075_is_multiply_prime_entail_wit_1_split_goal_1 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  ~((HasFactorBetween a_pre 2 2 ))
.

Definition p075_is_multiply_prime_entail_wit_1_split_goal_2 := 
forall (a_pre: Z) (PreH1 : (a_pre >= 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  (ExtractedPrimeFactors a_pre a_pre 0 )
.

Definition p075_is_multiply_prime_entail_wit_2 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((i * i ) <= a)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46341)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : ~((HasFactorBetween a 2 i ))) (PreH9 : (i <= a)) ,
  TT && emp 
|--
  “ (2 <= i) ” 
  &&  “ (i <= 46340) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre <= 2147395600) ” 
  &&  “ (0 <= num) ” 
  &&  “ (ExtractedPrimeFactors a_pre a num ) ” 
  &&  “ ~((HasFactorBetween a 2 i )) ” 
  &&  “ (i <= a) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((i * i ) <= a)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46341)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : ~((HasFactorBetween a 2 i ))) (PreH9 : (i <= a)) ,
  TT && emp 
|--
  “ (i <= 46340) ”
  &&  emp
).

Definition p075_is_multiply_prime_entail_wit_2_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((i * i ) <= a)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46341)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : ~((HasFactorBetween a 2 i ))) (PreH9 : (i <= a)) ,
  (i <= 46340)
.

Definition p075_is_multiply_prime_entail_wit_3 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (2 <= i) ” 
  &&  “ (i <= 46340) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre <= 2147395600) ” 
  &&  “ (0 <= (num + 1 )) ” 
  &&  “ (ExtractedPrimeFactors a_pre (a ÷ i ) (num + 1 ) ) ” 
  &&  “ ~((HasFactorBetween (a ÷ i ) 2 i )) ” 
  &&  “ (i <= (a ÷ i )) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (i <= (a ÷ i )) ” 
  &&  “ ~((HasFactorBetween (a ÷ i ) 2 i )) ” 
  &&  “ (ExtractedPrimeFactors a_pre (a ÷ i ) (num + 1 ) ) ”
  &&  emp
).

Definition p075_is_multiply_prime_entail_wit_3_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  (i <= (a ÷ i ))
.

Definition p075_is_multiply_prime_entail_wit_3_split_goal_2 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ~((HasFactorBetween (a ÷ i ) 2 i ))
.

Definition p075_is_multiply_prime_entail_wit_3_split_goal_3 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  (ExtractedPrimeFactors a_pre (a ÷ i ) (num + 1 ) )
.

Definition p075_is_multiply_prime_entail_wit_4_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= 46340)) (PreH4 : (2 <= a_pre)) (PreH5 : (a_pre <= 2147395600)) (PreH6 : (0 <= num)) (PreH7 : (ExtractedPrimeFactors a_pre a num )) (PreH8 : ~((HasFactorBetween a 2 i ))) (PreH9 : (i <= a)) ,
  TT && emp 
|--
  (“ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 46341) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre <= 2147395600) ” 
  &&  “ (0 <= num) ” 
  &&  “ (ExtractedPrimeFactors a_pre a num ) ” 
  &&  “ (a < (i + 1 )) ” 
  &&  “ (prime a ) ”
  &&  emp)
  ||
  (“ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 46341) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre <= 2147395600) ” 
  &&  “ (0 <= num) ” 
  &&  “ (ExtractedPrimeFactors a_pre a num ) ” 
  &&  “ ~((HasFactorBetween a 2 (i + 1 ) )) ” 
  &&  “ ((i + 1 ) <= a) ”
  &&  emp)
.

Definition p075_is_multiply_prime_entail_wit_4_2 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 46341) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre <= 2147395600) ” 
  &&  “ (0 <= num) ” 
  &&  “ (ExtractedPrimeFactors a_pre a num ) ” 
  &&  “ (a < (i + 1 )) ” 
  &&  “ (prime a ) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (prime a ) ”
  &&  emp
).

Definition p075_is_multiply_prime_entail_wit_4_2_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46340)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  (prime a )
.

Definition p075_is_multiply_prime_return_wit_1 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~((multiply_prime a_pre )) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  TT && emp 
|--
  “ ~((multiply_prime a_pre )) ”
  &&  emp
).

Definition p075_is_multiply_prime_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  ~((multiply_prime a_pre ))
.

Definition p075_is_multiply_prime_return_wit_2 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~((multiply_prime a_pre )) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ ~((multiply_prime a_pre )) ”
  &&  emp
).

Definition p075_is_multiply_prime_return_wit_2_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  ~((multiply_prime a_pre ))
.

Definition p075_is_multiply_prime_return_wit_3 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (multiply_prime a_pre ) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  TT && emp 
|--
  “ (multiply_prime a_pre ) ”
  &&  emp
).

Definition p075_is_multiply_prime_return_wit_3_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : (a < i)) (PreH10 : (prime a )) ,
  (multiply_prime a_pre )
.

Definition p075_is_multiply_prime_return_wit_4 := 
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (multiply_prime a_pre ) ”
  &&  emp
) \/
(
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  TT && emp 
|--
  “ (multiply_prime a_pre ) ”
  &&  emp
).

Definition p075_is_multiply_prime_return_wit_4_split_goal_1 := 
forall (a_pre: Z) (a: Z) (num: Z) (i: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (2 <= i)) (PreH4 : (i <= 46341)) (PreH5 : (2 <= a_pre)) (PreH6 : (a_pre <= 2147395600)) (PreH7 : (0 <= num)) (PreH8 : (ExtractedPrimeFactors a_pre a num )) (PreH9 : ~((HasFactorBetween a 2 i ))) (PreH10 : (i <= a)) ,
  (multiply_prime a_pre )
.

Definition p075_is_multiply_prime_return_wit_5 := 
(
forall (a_pre: Z) (PreH1 : (a_pre < 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~((multiply_prime a_pre )) ”
  &&  emp
) \/
(
forall (a_pre: Z) (PreH1 : (a_pre < 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  TT && emp 
|--
  “ ~((multiply_prime a_pre )) ”
  &&  emp
).

Definition p075_is_multiply_prime_return_wit_5_split_goal_1 := 
forall (a_pre: Z) (PreH1 : (a_pre < 2)) (PreH2 : (0 <= a_pre)) (PreH3 : (a_pre <= 2147395600)) ,
  ~((multiply_prime a_pre ))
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
Axiom proof_of_p075_is_multiply_prime_safety_wit_14 : p075_is_multiply_prime_safety_wit_14.
Axiom proof_of_p075_is_multiply_prime_safety_wit_15 : p075_is_multiply_prime_safety_wit_15.
Axiom proof_of_p075_is_multiply_prime_safety_wit_16 : p075_is_multiply_prime_safety_wit_16.
Axiom proof_of_p075_is_multiply_prime_safety_wit_17 : p075_is_multiply_prime_safety_wit_17.
Axiom proof_of_p075_is_multiply_prime_safety_wit_18 : p075_is_multiply_prime_safety_wit_18.
Axiom proof_of_p075_is_multiply_prime_safety_wit_19 : p075_is_multiply_prime_safety_wit_19.
Axiom proof_of_p075_is_multiply_prime_safety_wit_20 : p075_is_multiply_prime_safety_wit_20.
Axiom proof_of_p075_is_multiply_prime_entail_wit_1 : p075_is_multiply_prime_entail_wit_1.
Axiom proof_of_p075_is_multiply_prime_entail_wit_2 : p075_is_multiply_prime_entail_wit_2.
Axiom proof_of_p075_is_multiply_prime_entail_wit_3 : p075_is_multiply_prime_entail_wit_3.
Axiom proof_of_p075_is_multiply_prime_entail_wit_4_1 : p075_is_multiply_prime_entail_wit_4_1.
Axiom proof_of_p075_is_multiply_prime_entail_wit_4_2 : p075_is_multiply_prime_entail_wit_4_2.
Axiom proof_of_p075_is_multiply_prime_return_wit_1 : p075_is_multiply_prime_return_wit_1.
Axiom proof_of_p075_is_multiply_prime_return_wit_2 : p075_is_multiply_prime_return_wit_2.
Axiom proof_of_p075_is_multiply_prime_return_wit_3 : p075_is_multiply_prime_return_wit_3.
Axiom proof_of_p075_is_multiply_prime_return_wit_4 : p075_is_multiply_prime_return_wit_4.
Axiom proof_of_p075_is_multiply_prime_return_wit_5 : p075_is_multiply_prime_return_wit_5.

End VC_Correct.
