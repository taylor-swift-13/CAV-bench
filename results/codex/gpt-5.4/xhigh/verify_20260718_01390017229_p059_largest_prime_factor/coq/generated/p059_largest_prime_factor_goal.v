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
Require Import p059_largest_prime_factor.
Local Open Scope sac.

(*----- Function largest_prime_factor -----*)

Definition largest_prime_factor_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (problem_59_pre n_pre )) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition largest_prime_factor_safety_wit_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (2 <= i)) (PreH4 : (i <= INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (lpf_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition largest_prime_factor_safety_wit_3 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (2 <= i)) (PreH4 : (i <= INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition largest_prime_factor_safety_wit_4 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (2 <= i)) (PreH4 : (i <= INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition largest_prime_factor_safety_wit_5 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition largest_prime_factor_safety_wit_6 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition largest_prime_factor_safety_wit_6_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition largest_prime_factor_safety_wit_6_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition largest_prime_factor_safety_wit_7 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition largest_prime_factor_safety_wit_7_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition largest_prime_factor_safety_wit_7_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition largest_prime_factor_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (problem_59_pre n_pre )) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= INT_MAX) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (lpf_inv n_pre n_pre 2 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (problem_59_pre n_pre )) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (lpf_inv n_pre n_pre 2 ) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (problem_59_pre n_pre )) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) ,
  (lpf_inv n_pre n_pre 2 )
.

Definition largest_prime_factor_entail_wit_2 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_inv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (lpf_while_inv n_pre n i ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_inv n_pre n i )) ,
  TT && emp 
|--
  “ (lpf_while_inv n_pre n i ) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_inv n_pre n i )) ,
  (lpf_while_inv n_pre n i )
.

Definition largest_prime_factor_entail_wit_3 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (2 <= (n ÷ i )) ” 
  &&  “ ((n ÷ i ) <= INT_MAX) ” 
  &&  “ (lpf_while_inv n_pre (n ÷ i ) i ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  TT && emp 
|--
  “ (lpf_while_inv n_pre (n ÷ i ) i ) ” 
  &&  “ ((n ÷ i ) <= INT_MAX) ” 
  &&  “ (2 <= (n ÷ i )) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  (lpf_while_inv n_pre (n ÷ i ) i )
.

Definition largest_prime_factor_entail_wit_3_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((n ÷ i ) <= INT_MAX)
.

Definition largest_prime_factor_entail_wit_3_split_goal_3 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n > i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  (2 <= (n ÷ i ))
.

Definition largest_prime_factor_entail_wit_4_1 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (lpf_inv n_pre n (i + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  TT && emp 
|--
  “ (lpf_inv n_pre n (i + 1 ) ) ” 
  &&  “ ((i + 1 ) <= INT_MAX) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_4_1_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  (lpf_inv n_pre n (i + 1 ) )
.

Definition largest_prime_factor_entail_wit_4_1_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_while_inv n_pre n i )) ,
  ((i + 1 ) <= INT_MAX)
.

Definition largest_prime_factor_entail_wit_4_2 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (lpf_inv n_pre n (i + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  TT && emp 
|--
  “ (lpf_inv n_pre n (i + 1 ) ) ” 
  &&  “ ((i + 1 ) <= INT_MAX) ”
  &&  emp
).

Definition largest_prime_factor_entail_wit_4_2_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  (lpf_inv n_pre n (i + 1 ) )
.

Definition largest_prime_factor_entail_wit_4_2_split_goal_2 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (n <= i)) (PreH2 : ((n % ( i ) ) = 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (2 <= i)) (PreH6 : (i <= INT_MAX)) (PreH7 : (2 <= n)) (PreH8 : (n <= INT_MAX)) (PreH9 : (lpf_while_inv n_pre n i )) ,
  ((i + 1 ) <= INT_MAX)
.

Definition largest_prime_factor_return_wit_1 := 
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_inv n_pre n i )) ,
  TT && emp 
|--
  “ (problem_59_spec n_pre n ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_inv n_pre n i )) ,
  TT && emp 
|--
  “ (problem_59_spec n_pre n ) ”
  &&  emp
).

Definition largest_prime_factor_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (n: Z) (i: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (2 <= i)) (PreH5 : (i <= INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : (lpf_inv n_pre n i )) ,
  (problem_59_spec n_pre n )
.

Module Type VC_Correct.


Axiom proof_of_largest_prime_factor_safety_wit_1 : largest_prime_factor_safety_wit_1.
Axiom proof_of_largest_prime_factor_safety_wit_2 : largest_prime_factor_safety_wit_2.
Axiom proof_of_largest_prime_factor_safety_wit_3 : largest_prime_factor_safety_wit_3.
Axiom proof_of_largest_prime_factor_safety_wit_4 : largest_prime_factor_safety_wit_4.
Axiom proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Axiom proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Axiom proof_of_largest_prime_factor_safety_wit_7 : largest_prime_factor_safety_wit_7.
Axiom proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Axiom proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Axiom proof_of_largest_prime_factor_entail_wit_3 : largest_prime_factor_entail_wit_3.
Axiom proof_of_largest_prime_factor_entail_wit_4_1 : largest_prime_factor_entail_wit_4_1.
Axiom proof_of_largest_prime_factor_entail_wit_4_2 : largest_prime_factor_entail_wit_4_2.
Axiom proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.

End VC_Correct.
