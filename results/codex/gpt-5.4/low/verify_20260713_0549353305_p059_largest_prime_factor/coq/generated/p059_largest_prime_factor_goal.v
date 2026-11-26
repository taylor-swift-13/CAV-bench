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
Require Import SimpleC.EE.CAV.verify_20260713_0549353305_p059_largest_prime_factor.p059_largest_prime_factor_lib.
Local Open Scope sac.

(*----- Function p059_largest_prime_factor -----*)

Definition p059_largest_prime_factor_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 1000000000)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p059_largest_prime_factor_safety_wit_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (2 <= n)) (PreH3 : (n <= n_pre)) (PreH4 : (OuterInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p059_largest_prime_factor_safety_wit_3 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p059_largest_prime_factor_safety_wit_4 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (2 <= i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p059_largest_prime_factor_safety_wit_5 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p059_largest_prime_factor_safety_wit_6 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p059_largest_prime_factor_safety_wit_6_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p059_largest_prime_factor_safety_wit_6_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p059_largest_prime_factor_safety_wit_7 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p059_largest_prime_factor_safety_wit_7_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p059_largest_prime_factor_safety_wit_7_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p059_largest_prime_factor_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 1000000000)) ,
  TT && emp 
|--
  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= n_pre) ” 
  &&  “ (OuterInv n_pre n_pre 2 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 1000000000)) ,
  TT && emp 
|--
  “ (OuterInv n_pre n_pre 2 ) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 1000000000)) ,
  (OuterInv n_pre n_pre 2 )
.

Definition p059_largest_prime_factor_entail_wit_2 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (InnerInv n_pre n i ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  TT && emp 
|--
  “ (InnerInv n_pre n i ) ” 
  &&  “ (i <= n) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  (InnerInv n_pre n i )
.

Definition p059_largest_prime_factor_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  (i <= n)
.

Definition p059_largest_prime_factor_entail_wit_3 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= i) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= (n ÷ i )) ” 
  &&  “ ((n ÷ i ) <= n_pre) ” 
  &&  “ (InnerInv n_pre (n ÷ i ) i ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  TT && emp 
|--
  “ (InnerInv n_pre (n ÷ i ) i ) ” 
  &&  “ ((n ÷ i ) <= n_pre) ” 
  &&  “ (2 <= (n ÷ i )) ” 
  &&  “ (i <= (n ÷ i )) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  (InnerInv n_pre (n ÷ i ) i )
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  ((n ÷ i ) <= n_pre)
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_3 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  (2 <= (n ÷ i ))
.

Definition p059_largest_prime_factor_entail_wit_3_split_goal_4 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  (i <= (n ÷ i ))
.

Definition p059_largest_prime_factor_entail_wit_4_1 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= (i + 1 )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (OuterInv n_pre n (i + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  TT && emp 
|--
  “ (OuterInv n_pre n (i + 1 ) ) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_4_1_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= i)) (PreH3 : (i <= n)) (PreH4 : (2 <= n)) (PreH5 : (n <= n_pre)) (PreH6 : (InnerInv n_pre n i )) ,
  (OuterInv n_pre n (i + 1 ) )
.

Definition p059_largest_prime_factor_entail_wit_4_2 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= (i + 1 )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (OuterInv n_pre n (i + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  TT && emp 
|--
  “ (OuterInv n_pre n (i + 1 ) ) ”
  &&  emp
).

Definition p059_largest_prime_factor_entail_wit_4_2_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (2 <= n)) (PreH6 : (n <= n_pre)) (PreH7 : (InnerInv n_pre n i )) ,
  (OuterInv n_pre n (i + 1 ) )
.

Definition p059_largest_prime_factor_return_wit_1 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  TT && emp 
|--
  “ (LargestPrimeFactor n_pre n ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  TT && emp 
|--
  “ (LargestPrimeFactor n_pre n ) ”
  &&  emp
).

Definition p059_largest_prime_factor_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= i)) (PreH3 : (2 <= n)) (PreH4 : (n <= n_pre)) (PreH5 : (OuterInv n_pre n i )) ,
  (LargestPrimeFactor n_pre n )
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
