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
Require Import
      SimpleC.EE.CAV.verify_20260715_235922v_p059_largest_prime_factor.p059_largest_prime_factor_lib.
Local Open Scope sac.

(*----- Function p059_largest_prime_factor -----*)

Definition p059_largest_prime_factor_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p059_largest_prime_factor_safety_wit_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= n_pre)) (PreH3 : ((n_pre % ( n ) ) = 0)) (PreH4 : (2 <= i)) (PreH5 : (NoFactorBefore n i )) (PreH6 : (PrimeFactorBound n_pre n i )) (PreH7 : (FactorizedByBelow n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p059_largest_prime_factor_safety_wit_3 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= n_pre)) (PreH3 : ((n_pre % ( n ) ) = 0)) (PreH4 : (2 <= i)) (PreH5 : (NoFactorBefore n i )) (PreH6 : (PrimeFactorBound n_pre n i )) (PreH7 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH8 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p059_largest_prime_factor_safety_wit_4 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= n_pre)) (PreH3 : ((n_pre % ( n ) ) = 0)) (PreH4 : (2 <= i)) (PreH5 : (NoFactorBefore n i )) (PreH6 : (PrimeFactorBound n_pre n i )) (PreH7 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH8 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p059_largest_prime_factor_safety_wit_5 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p059_largest_prime_factor_safety_wit_6 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p059_largest_prime_factor_safety_wit_6_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p059_largest_prime_factor_safety_wit_6_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p059_largest_prime_factor_safety_wit_7 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p059_largest_prime_factor_safety_wit_7_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p059_largest_prime_factor_safety_wit_7_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p059_largest_prime_factor_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= n_pre) ” 
  &&  “ ((n_pre % ( n_pre ) ) = 0) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (NoFactorBefore n_pre 2 ) ” 
  &&  “ (PrimeFactorBound n_pre n_pre 2 ) ” 
  &&  “ (FactorizedByBelow n_pre n_pre 2 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  TT && emp 
|--
  “ (FactorizedByBelow n_pre n_pre 2 ) ” 
  &&  “ (PrimeFactorBound n_pre n_pre 2 ) ” 
  &&  “ (NoFactorBefore n_pre 2 ) ” 
  &&  “ ((n_pre % ( n_pre ) ) = 0) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  (FactorizedByBelow n_pre n_pre 2 )
.

Definition p059_largest_prime_factor_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  (PrimeFactorBound n_pre n_pre 2 )
.

Definition p059_largest_prime_factor_entail_wit_1_split_goal_3 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  (NoFactorBefore n_pre 2 )
.

Definition p059_largest_prime_factor_entail_wit_1_split_goal_4 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  ((n_pre % ( n_pre ) ) = 0)
.

Definition p059_largest_prime_factor_entail_wit_2 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ ((n_pre % ( n ) ) = 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (NoFactorBefore n i ) ” 
  &&  “ (PrimeFactorBound n_pre n i ) ” 
  &&  “ (FactorizedByBelow n_pre n (i + 1 ) ) ” 
  &&  “ (QuotientKeepsCurrentFactor n_pre n i ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  TT && emp 
|--
  “ (QuotientKeepsCurrentFactor n_pre n i ) ” 
  &&  “ (FactorizedByBelow n_pre n (i + 1 ) ) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  (QuotientKeepsCurrentFactor n_pre n i )
.

Definition p059_largest_prime_factor_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  (FactorizedByBelow n_pre n (i + 1 ) )
.

Definition p059_largest_prime_factor_entail_wit_3 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= (n ÷ i )) ” 
  &&  “ ((n ÷ i ) <= n_pre) ” 
  &&  “ ((n_pre % ( (n ÷ i ) ) ) = 0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (NoFactorBefore (n ÷ i ) i ) ” 
  &&  “ (PrimeFactorBound n_pre (n ÷ i ) i ) ” 
  &&  “ (FactorizedByBelow n_pre (n ÷ i ) (i + 1 ) ) ” 
  &&  “ (QuotientKeepsCurrentFactor n_pre (n ÷ i ) i ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  TT && emp 
|--
  “ (QuotientKeepsCurrentFactor n_pre (n ÷ i ) i ) ” 
  &&  “ (FactorizedByBelow n_pre (n ÷ i ) (i + 1 ) ) ” 
  &&  “ (PrimeFactorBound n_pre (n ÷ i ) i ) ” 
  &&  “ (NoFactorBefore (n ÷ i ) i ) ” 
  &&  “ ((n_pre % ( (n ÷ i ) ) ) = 0) ” 
  &&  “ ((n ÷ i ) <= n_pre) ” 
  &&  “ (2 <= (n ÷ i )) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (QuotientKeepsCurrentFactor n_pre (n ÷ i ) i )
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (FactorizedByBelow n_pre (n ÷ i ) (i + 1 ) )
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_3 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (PrimeFactorBound n_pre (n ÷ i ) i )
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_4 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (NoFactorBefore (n ÷ i ) i )
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_5 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((n_pre % ( (n ÷ i ) ) ) = 0)
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_6 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  ((n ÷ i ) <= n_pre)
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_7 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (2 <= (n ÷ i ))
.

Definition p059_largest_prime_factor_entail_wit_4_1 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ ((n_pre % ( n ) ) = 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (NoFactorBefore n (i + 1 ) ) ” 
  &&  “ (PrimeFactorBound n_pre n (i + 1 ) ) ” 
  &&  “ (FactorizedByBelow n_pre n (i + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  TT && emp 
|--
  “ (PrimeFactorBound n_pre n (i + 1 ) ) ” 
  &&  “ (NoFactorBefore n (i + 1 ) ) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_4_1_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (PrimeFactorBound n_pre n (i + 1 ) )
.

Definition p059_largest_prime_factor_entail_wit_4_1_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH9 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (NoFactorBefore n (i + 1 ) )
.

Definition p059_largest_prime_factor_entail_wit_4_2 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ ((n_pre % ( n ) ) = 0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (NoFactorBefore n (i + 1 ) ) ” 
  &&  “ (PrimeFactorBound n_pre n (i + 1 ) ) ” 
  &&  “ (FactorizedByBelow n_pre n (i + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  TT && emp 
|--
  “ (PrimeFactorBound n_pre n (i + 1 ) ) ” 
  &&  “ (NoFactorBefore n (i + 1 ) ) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_4_2_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (PrimeFactorBound n_pre n (i + 1 ) )
.

Definition p059_largest_prime_factor_entail_wit_4_2_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : ((n_pre % ( n ) ) = 0)) (PreH6 : (2 <= i)) (PreH7 : (NoFactorBefore n i )) (PreH8 : (PrimeFactorBound n_pre n i )) (PreH9 : (FactorizedByBelow n_pre n (i + 1 ) )) (PreH10 : (QuotientKeepsCurrentFactor n_pre n i )) ,
  (NoFactorBefore n (i + 1 ) )
.

Definition p059_largest_prime_factor_return_wit_1 := 
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ ((n_pre % ( n ) ) = 0) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < n)) -> ((n % ( d ) ) <> 0)) ” 
  &&  “ forall (p: Z) , (((((2 <= p) /\ (p <= n_pre)) /\ ((n_pre % ( p ) ) = 0)) /\ forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < p)) -> ((p % ( d_2 ) ) <> 0))) -> (p <= n)) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  TT && emp 
|--
  “ ((((2 <= n) /\ (n_pre <= n)) /\ True) /\ True) ” 
  &&  “ (((n % ( 2 ) ) <> 0) /\ ((n % ( (n - 1 ) ) ) <> 0)) ”
  &&  emp
).

Definition p059_largest_prime_factor_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  ((((2 <= n) /\ (n_pre <= n)) /\ True) /\ True)
.

Definition p059_largest_prime_factor_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (i: Z) (n: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : ((n_pre % ( n ) ) = 0)) (PreH5 : (2 <= i)) (PreH6 : (NoFactorBefore n i )) (PreH7 : (PrimeFactorBound n_pre n i )) (PreH8 : (FactorizedByBelow n_pre n i )) ,
  (((n % ( 2 ) ) <> 0) /\ ((n % ( (n - 1 ) ) ) <> 0))
.

Module Type VC_Correct.


Axiom proof_of_p059_largest_prime_factor_safety_wit_1 : p059_largest_prime_factor_safety_wit_1.
Axiom proof_of_p059_largest_prime_factor_safety_wit_2 : p059_largest_prime_factor_safety_wit_2.
Axiom proof_of_p059_largest_prime_factor_safety_wit_3 : p059_largest_prime_factor_safety_wit_3.
Axiom proof_of_p059_largest_prime_factor_safety_wit_4 : p059_largest_prime_factor_safety_wit_4.
Axiom proof_of_p059_largest_prime_factor_safety_wit_5 : p059_largest_prime_factor_safety_wit_5.
Axiom proof_of_p059_largest_prime_factor_safety_wit_6 : p059_largest_prime_factor_safety_wit_6.
Axiom proof_of_p059_largest_prime_factor_safety_wit_7 : p059_largest_prime_factor_safety_wit_7.
Axiom proof_of_p059_largest_prime_factor_entail_wit_1 : p059_largest_prime_factor_entail_wit_1.
Axiom proof_of_p059_largest_prime_factor_entail_wit_2 : p059_largest_prime_factor_entail_wit_2.
Axiom proof_of_p059_largest_prime_factor_entail_wit_3 : p059_largest_prime_factor_entail_wit_3.
Axiom proof_of_p059_largest_prime_factor_entail_wit_4_1 : p059_largest_prime_factor_entail_wit_4_1.
Axiom proof_of_p059_largest_prime_factor_entail_wit_4_2 : p059_largest_prime_factor_entail_wit_4_2.
Axiom proof_of_p059_largest_prime_factor_return_wit_1 : p059_largest_prime_factor_return_wit_1.

End VC_Correct.
