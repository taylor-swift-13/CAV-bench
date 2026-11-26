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
Require Import p131_digits.
Local Open Scope sac.

(*----- Function p131_digits -----*)

Definition p131_digits_safety_wit_1 := 
forall (n_pre: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ”
  &&  ((( &( "has" ) )) # Int  |->_)
  **  ((( &( "prod" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p131_digits_safety_wit_2 := 
forall (n_pre: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ”
  &&  ((( &( "prod" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p131_digits_safety_wit_3 := 
forall (n_pre: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ”
  &&  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "prod" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p131_digits_safety_wit_4 := 
forall (n_pre: Z) ,
  “ (n_pre = 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ”
  &&  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "prod" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ False ”
.

Definition p131_digits_safety_wit_5 := 
forall (n_pre: Z) (prod: Z) (has: Z) (n: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p131_digits_safety_wit_6 := 
forall (n_pre: Z) (prod: Z) (has: Z) (n: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ ((n <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p131_digits_safety_wit_7 := 
forall (n_pre: Z) (prod: Z) (has: Z) (n: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p131_digits_safety_wit_8 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ ((d <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p131_digits_safety_wit_9 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p131_digits_safety_wit_10 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p131_digits_safety_wit_11 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (1 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((prod * d ) <= (tail_odd_prod (n_pre))) ” 
  &&  “ ((digits_state ((n ÷ 10 )) ((prod * d )) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p131_digits_safety_wit_12 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (1 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((prod * d ) <= (tail_odd_prod (n_pre))) ” 
  &&  “ ((digits_state ((n ÷ 10 )) ((prod * d )) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> 1)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ ((prod * d ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (prod * d )) ”
.

Definition p131_digits_safety_wit_13 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ ((n <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p131_digits_safety_wit_14 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p131_digits_safety_wit_15 := 
forall (n_pre: Z) (n: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p131_digits_safety_wit_16 := 
forall (n_pre: Z) (n: Z) (has: Z) (prod: Z) ,
  “ (has = 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "prod" ) )) # Int  |-> prod)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p131_digits_entail_wit_1 := 
forall (n_pre: Z) ,
  “ (n_pre <> 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= INT_MAX) ” 
  &&  “ ((digits_state (n_pre) (1) (0)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_2 := 
forall (n_pre: Z) (prod: Z) (has: Z) (n: Z) ,
  “ (n > 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ ((n % ( 10 ) ) = (n % ( 10 ) )) ” 
  &&  “ (0 <= (n % ( 10 ) )) ” 
  &&  “ ((n % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_3 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ ((d % ( 2 ) ) = 1) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (1 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((prod * d ) <= (tail_odd_prod (n_pre))) ” 
  &&  “ ((digits_state ((n ÷ 10 )) ((prod * d )) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_4 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (1 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((prod * d ) <= (tail_odd_prod (n_pre))) ” 
  &&  “ ((digits_state ((n ÷ 10 )) ((prod * d )) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (1 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 <= (prod * d )) ” 
  &&  “ ((prod * d ) <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) ((prod * d )) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_5_1 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (1 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (has = 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_5_2 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ ((d % ( 2 ) ) <> 1) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_6 := 
forall (n_pre: Z) (n: Z) (d: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 < n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (d = (n % ( 10 ) )) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= (n ÷ 10 )) ” 
  &&  “ ((n ÷ 10 ) <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state ((n ÷ 10 )) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_7 := 
forall (n_pre: Z) (d: Z) (n: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_8 := 
forall (n_pre: Z) (prod: Z) (has: Z) (n: Z) ,
  “ (n <= 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= n_pre) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (n) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_entail_wit_9 := 
forall (n_pre: Z) (n: Z) (has: Z) (prod: Z) ,
  “ (has <> 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (problem_131_pre n_pre ) ” 
  &&  “ (has = 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
.

Definition p131_digits_return_wit_1 := 
forall (n_pre: Z) (has: Z) (prod: Z) ,
  “ (problem_131_pre n_pre ) ” 
  &&  “ (has = 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (1)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_spec n_pre prod ) ”
  &&  emp
.

Definition p131_digits_return_wit_2 := 
forall (n_pre: Z) (n: Z) (has: Z) (prod: Z) ,
  “ (has = 0) ” 
  &&  “ (problem_131_pre n_pre ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((tail_odd_prod (n_pre)) <= INT_MAX) ” 
  &&  “ (n = 0) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (1 <= prod) ” 
  &&  “ (prod <= INT_MAX) ” 
  &&  “ ((digits_state (0) (prod) (has)) = (digits_state (n_pre) (1) (0))) ”
  &&  emp
|--
  “ (problem_131_spec n_pre 0 ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p131_digits_safety_wit_1 : p131_digits_safety_wit_1.
Axiom proof_of_p131_digits_safety_wit_2 : p131_digits_safety_wit_2.
Axiom proof_of_p131_digits_safety_wit_3 : p131_digits_safety_wit_3.
Axiom proof_of_p131_digits_safety_wit_4 : p131_digits_safety_wit_4.
Axiom proof_of_p131_digits_safety_wit_5 : p131_digits_safety_wit_5.
Axiom proof_of_p131_digits_safety_wit_6 : p131_digits_safety_wit_6.
Axiom proof_of_p131_digits_safety_wit_7 : p131_digits_safety_wit_7.
Axiom proof_of_p131_digits_safety_wit_8 : p131_digits_safety_wit_8.
Axiom proof_of_p131_digits_safety_wit_9 : p131_digits_safety_wit_9.
Axiom proof_of_p131_digits_safety_wit_10 : p131_digits_safety_wit_10.
Axiom proof_of_p131_digits_safety_wit_11 : p131_digits_safety_wit_11.
Axiom proof_of_p131_digits_safety_wit_12 : p131_digits_safety_wit_12.
Axiom proof_of_p131_digits_safety_wit_13 : p131_digits_safety_wit_13.
Axiom proof_of_p131_digits_safety_wit_14 : p131_digits_safety_wit_14.
Axiom proof_of_p131_digits_safety_wit_15 : p131_digits_safety_wit_15.
Axiom proof_of_p131_digits_safety_wit_16 : p131_digits_safety_wit_16.
Axiom proof_of_p131_digits_entail_wit_1 : p131_digits_entail_wit_1.
Axiom proof_of_p131_digits_entail_wit_2 : p131_digits_entail_wit_2.
Axiom proof_of_p131_digits_entail_wit_3 : p131_digits_entail_wit_3.
Axiom proof_of_p131_digits_entail_wit_4 : p131_digits_entail_wit_4.
Axiom proof_of_p131_digits_entail_wit_5_1 : p131_digits_entail_wit_5_1.
Axiom proof_of_p131_digits_entail_wit_5_2 : p131_digits_entail_wit_5_2.
Axiom proof_of_p131_digits_entail_wit_6 : p131_digits_entail_wit_6.
Axiom proof_of_p131_digits_entail_wit_7 : p131_digits_entail_wit_7.
Axiom proof_of_p131_digits_entail_wit_8 : p131_digits_entail_wit_8.
Axiom proof_of_p131_digits_entail_wit_9 : p131_digits_entail_wit_9.
Axiom proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Axiom proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.

End VC_Correct.
