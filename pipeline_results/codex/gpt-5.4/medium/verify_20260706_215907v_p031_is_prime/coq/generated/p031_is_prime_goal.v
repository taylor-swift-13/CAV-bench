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

(*----- Function p031_is_prime -----*)

Definition p031_is_prime_safety_wit_1 := 
forall (n_pre: Z) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p031_is_prime_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (n_pre < 2)) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p031_is_prime_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre >= 2)) ,
  ((( &( "i" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p031_is_prime_safety_wit_4 := 
forall (n_pre: Z) (i: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (2 <= i)) (PreH3 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((n_pre <> (-9223372036854775808)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p031_is_prime_safety_wit_5 := 
forall (n_pre: Z) (i: Z) (PreH1 : (i <= (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((n_pre <> (-9223372036854775808)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p031_is_prime_safety_wit_6 := 
forall (n_pre: Z) (i: Z) (PreH1 : (i <= (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p031_is_prime_safety_wit_7 := 
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p031_is_prime_safety_wit_8 := 
(
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((i + 1 ) <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((i + 1 ) <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= (i + 1 )) ”
).

Definition p031_is_prime_safety_wit_8_split_goal_1 := 
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((i + 1 ) <= 9223372036854775807) ”
.

Definition p031_is_prime_safety_wit_8_split_goal_2 := 
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
  **  ((( &( "i" ) )) # Int64  |-> i)
|--
  “ ((-9223372036854775808) <= (i + 1 )) ”
.

Definition p031_is_prime_safety_wit_9 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : forall (d: Z) , (((2 <= d) /\ (d < n_pre)) -> ((n_pre % ( d ) ) <> 0))) ,
  ((( &( "n" ) )) # Int64  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p031_is_prime_entail_wit_1 := 
forall (n_pre: Z) (PreH1 : (n_pre >= 2)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (2 <= 2) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < 2)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp
.

Definition p031_is_prime_entail_wit_2 := 
(
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  TT && emp 
|--
  “ (((n_pre % ( 2 ) ) <> 0) /\ ((n_pre % ( ((i + 1 ) - 1 ) ) ) <> 0)) ”
  &&  emp
).

Definition p031_is_prime_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ((n_pre % ( d ) ) <> 0))) ,
  TT && emp 
|--
  “ (((n_pre % ( 2 ) ) <> 0) /\ ((n_pre % ( ((i + 1 ) - 1 ) ) ) <> 0)) ”
.

Definition p031_is_prime_entail_wit_3 := 
(
forall (n_pre: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ((n_pre % ( d_2 ) ) <> 0))) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < n_pre)) -> ((n_pre % ( d ) ) <> 0)) ”
  &&  emp
) \/
(
forall (n_pre: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ((n_pre % ( d_2 ) ) <> 0))) ,
  TT && emp 
|--
  “ (((n_pre % ( 2 ) ) <> 0) /\ ((n_pre % ( (n_pre - 1 ) ) ) <> 0)) ”
  &&  emp
).

Definition p031_is_prime_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ((n_pre % ( d_2 ) ) <> 0))) ,
  TT && emp 
|--
  “ (((n_pre % ( 2 ) ) <> 0) /\ ((n_pre % ( (n_pre - 1 ) ) ) <> 0)) ”
.

Definition p031_is_prime_return_wit_1 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) (PreH2 : forall (d_3: Z) , (((2 <= d_3) /\ (d_3 < n_pre)) -> ((n_pre % ( d_3 ) ) <> 0))) ,
  TT && emp 
|--
  (“ (1 = 0) ” 
  &&  “ (n_pre < 2) ”
  &&  emp)
  ||
  (EX (d: Z) ,
  “ (1 = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < n_pre) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  emp)
  ||
  (“ (1 = 1) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < n_pre)) -> ((n_pre % ( d_2 ) ) <> 0)) ”
  &&  emp)
.

Definition p031_is_prime_return_wit_2 := 
forall (n_pre: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d_3: Z) , (((2 <= d_3) /\ (d_3 < i)) -> ((n_pre % ( d_3 ) ) <> 0))) ,
  TT && emp 
|--
  (“ (0 = 0) ” 
  &&  “ (n_pre < 2) ”
  &&  emp)
  ||
  (EX (d: Z) ,
  “ (0 = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < n_pre) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  emp)
  ||
  (“ (0 = 1) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < n_pre)) -> ((n_pre % ( d_2 ) ) <> 0)) ”
  &&  emp)
.

Definition p031_is_prime_return_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre < 2)) ,
  TT && emp 
|--
  (“ (0 = 0) ” 
  &&  “ (n_pre < 2) ”
  &&  emp)
  ||
  (EX (d: Z) ,
  “ (0 = 0) ” 
  &&  “ (2 <= d) ” 
  &&  “ (d < n_pre) ” 
  &&  “ ((n_pre % ( d ) ) = 0) ”
  &&  emp)
  ||
  (“ (0 = 1) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < n_pre)) -> ((n_pre % ( d_2 ) ) <> 0)) ”
  &&  emp)
.

Module Type VC_Correct.


Axiom proof_of_p031_is_prime_safety_wit_1 : p031_is_prime_safety_wit_1.
Axiom proof_of_p031_is_prime_safety_wit_2 : p031_is_prime_safety_wit_2.
Axiom proof_of_p031_is_prime_safety_wit_3 : p031_is_prime_safety_wit_3.
Axiom proof_of_p031_is_prime_safety_wit_4 : p031_is_prime_safety_wit_4.
Axiom proof_of_p031_is_prime_safety_wit_5 : p031_is_prime_safety_wit_5.
Axiom proof_of_p031_is_prime_safety_wit_6 : p031_is_prime_safety_wit_6.
Axiom proof_of_p031_is_prime_safety_wit_7 : p031_is_prime_safety_wit_7.
Axiom proof_of_p031_is_prime_safety_wit_8 : p031_is_prime_safety_wit_8.
Axiom proof_of_p031_is_prime_safety_wit_9 : p031_is_prime_safety_wit_9.
Axiom proof_of_p031_is_prime_entail_wit_1 : p031_is_prime_entail_wit_1.
Axiom proof_of_p031_is_prime_entail_wit_2 : p031_is_prime_entail_wit_2.
Axiom proof_of_p031_is_prime_entail_wit_3 : p031_is_prime_entail_wit_3.
Axiom proof_of_p031_is_prime_return_wit_1 : p031_is_prime_return_wit_1.
Axiom proof_of_p031_is_prime_return_wit_2 : p031_is_prime_return_wit_2.
Axiom proof_of_p031_is_prime_return_wit_3 : p031_is_prime_return_wit_3.

End VC_Correct.
