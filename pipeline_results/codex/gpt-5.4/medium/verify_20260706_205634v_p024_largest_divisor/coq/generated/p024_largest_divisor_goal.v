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

(*----- Function p024_largest_divisor -----*)

Definition p024_largest_divisor_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (2 <= n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p024_largest_divisor_safety_wit_2 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : (2 <= n_pre)) (PreH2 : (2 <= i)) (PreH3 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p024_largest_divisor_safety_wit_3 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : (i <= (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p024_largest_divisor_safety_wit_4 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : (i <= (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p024_largest_divisor_safety_wit_5 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((n_pre <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p024_largest_divisor_safety_wit_6 := 
(
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p024_largest_divisor_safety_wit_6_split_goal_1 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p024_largest_divisor_safety_wit_6_split_goal_2 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p024_largest_divisor_safety_wit_7 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p024_largest_divisor_entail_wit_1 := 
forall (n_pre: Z) (k: Z) (PreH1 : (2 <= n_pre)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (2 <= 2) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < 2)) -> ~(exists (k: Z) , (n_pre = (d * k )))) ”
  &&  emp
.

Definition p024_largest_divisor_entail_wit_2 := 
forall (n_pre: Z) (k: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) <> 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d: Z) , (((2 <= d) /\ (d < i)) -> ~(exists (k: Z) , (n_pre = (d * k ))))) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ forall (d: Z) , (((2 <= d) /\ (d < (i + 1 ))) -> ~(exists (k: Z) , (n_pre = (d * k )))) ”
  &&  emp
.

Definition p024_largest_divisor_return_wit_1 := 
(
forall (n_pre: Z) (k_2: Z) (k_3: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ~(exists (k_3: Z) , (n_pre = (d_2 * k_3 ))))) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (1 <= 1) ” 
  &&  “ (1 < n_pre) ” 
  &&  “ (n_pre = (1 * k )) ” 
  &&  “ forall (d: Z) , ((((1 <= d) /\ (d < n_pre)) /\ exists (k_2: Z) , (n_pre = (d * k_2 ))) -> (d <= 1)) ”
  &&  emp
) \/
(
forall (n_pre: Z) (k_2: Z) (k_3: Z) (i: Z) (PreH1 : (i > (n_pre ÷ i ))) (PreH2 : (2 <= n_pre)) (PreH3 : (2 <= i)) (PreH4 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ~(exists (k_3: Z) , (n_pre = (d_2 * k_3 ))))) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (1 <= 1) ” 
  &&  “ (1 < n_pre) ” 
  &&  “ (n_pre = (1 * k )) ” 
  &&  “ forall (d: Z) , ((((1 <= d) /\ (d < n_pre)) /\ exists (k_2: Z) , (n_pre = (d * k_2 ))) -> (d <= 1)) ”
  &&  emp
).

Definition p024_largest_divisor_return_wit_2 := 
(
forall (n_pre: Z) (k_2: Z) (k_3: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ~(exists (k_3: Z) , (n_pre = (d_2 * k_3 ))))) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (1 <= (n_pre ÷ i )) ” 
  &&  “ ((n_pre ÷ i ) < n_pre) ” 
  &&  “ (n_pre = ((n_pre ÷ i ) * k )) ” 
  &&  “ forall (d: Z) , ((((1 <= d) /\ (d < n_pre)) /\ exists (k_2: Z) , (n_pre = (d * k_2 ))) -> (d <= (n_pre ÷ i ))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (k_2: Z) (k_3: Z) (i: Z) (PreH1 : ((n_pre % ( i ) ) = 0)) (PreH2 : (i <= (n_pre ÷ i ))) (PreH3 : (2 <= n_pre)) (PreH4 : (2 <= i)) (PreH5 : forall (d_2: Z) , (((2 <= d_2) /\ (d_2 < i)) -> ~(exists (k_3: Z) , (n_pre = (d_2 * k_3 ))))) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (1 <= (n_pre ÷ i )) ” 
  &&  “ ((n_pre ÷ i ) < n_pre) ” 
  &&  “ (n_pre = ((n_pre ÷ i ) * k )) ” 
  &&  “ forall (d: Z) , ((((1 <= d) /\ (d < n_pre)) /\ exists (k_2: Z) , (n_pre = (d * k_2 ))) -> (d <= (n_pre ÷ i ))) ”
  &&  emp
).

Module Type VC_Correct.


Axiom proof_of_p024_largest_divisor_safety_wit_1 : p024_largest_divisor_safety_wit_1.
Axiom proof_of_p024_largest_divisor_safety_wit_2 : p024_largest_divisor_safety_wit_2.
Axiom proof_of_p024_largest_divisor_safety_wit_3 : p024_largest_divisor_safety_wit_3.
Axiom proof_of_p024_largest_divisor_safety_wit_4 : p024_largest_divisor_safety_wit_4.
Axiom proof_of_p024_largest_divisor_safety_wit_5 : p024_largest_divisor_safety_wit_5.
Axiom proof_of_p024_largest_divisor_safety_wit_6 : p024_largest_divisor_safety_wit_6.
Axiom proof_of_p024_largest_divisor_safety_wit_7 : p024_largest_divisor_safety_wit_7.
Axiom proof_of_p024_largest_divisor_entail_wit_1 : p024_largest_divisor_entail_wit_1.
Axiom proof_of_p024_largest_divisor_entail_wit_2 : p024_largest_divisor_entail_wit_2.
Axiom proof_of_p024_largest_divisor_return_wit_1 : p024_largest_divisor_return_wit_1.
Axiom proof_of_p024_largest_divisor_return_wit_2 : p024_largest_divisor_return_wit_2.

End VC_Correct.
