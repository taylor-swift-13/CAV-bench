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
Require Import p075_is_multiply_prime.
Local Open Scope sac.

(*----- Function is_multiply_prime -----*)

Definition is_multiply_prime_safety_wit_1 := 
forall (a_pre: Z) (PreH1 : (problem_75_pre a_pre )) (PreH2 : (2 <= a_pre)) (PreH3 : (a_pre < 100)) ,
  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_multiply_prime_safety_wit_2 := 
forall (a_pre: Z) (PreH1 : (problem_75_pre a_pre )) (PreH2 : (2 <= a_pre)) (PreH3 : (a_pre < 100)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition is_multiply_prime_safety_wit_3 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (mp_outer_inv a_pre i a num )) (PreH2 : (2 <= i)) (PreH3 : (i <= 11)) (PreH4 : (2 <= a)) (PreH5 : (a < 100)) (PreH6 : (2 <= a_pre)) (PreH7 : (a_pre < 100)) (PreH8 : (0 <= num)) (PreH9 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition is_multiply_prime_safety_wit_4 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (mp_outer_inv a_pre i a num )) (PreH2 : (2 <= i)) (PreH3 : (i <= 10)) (PreH4 : (2 <= a)) (PreH5 : (a < 100)) (PreH6 : (2 <= a_pre)) (PreH7 : (a_pre < 100)) (PreH8 : (0 <= num)) (PreH9 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((a <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition is_multiply_prime_safety_wit_5 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (mp_outer_inv a_pre i a num )) (PreH2 : (2 <= i)) (PreH3 : (i <= 10)) (PreH4 : (2 <= a)) (PreH5 : (a < 100)) (PreH6 : (2 <= a_pre)) (PreH7 : (a_pre < 100)) (PreH8 : (0 <= num)) (PreH9 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_multiply_prime_safety_wit_6 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((a <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition is_multiply_prime_safety_wit_7 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((num + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition is_multiply_prime_safety_wit_8 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> (a ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_multiply_prime_safety_wit_9 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (mp_outer_inv a_pre i a num )) (PreH3 : (2 <= i)) (PreH4 : (i <= 10)) (PreH5 : (2 <= a)) (PreH6 : (a < 100)) (PreH7 : (2 <= a_pre)) (PreH8 : (a_pre < 100)) (PreH9 : (0 <= num)) (PreH10 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition is_multiply_prime_safety_wit_10 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition is_multiply_prime_safety_wit_11 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : ((i * i ) > a)) (PreH2 : (mp_outer_inv a_pre i a num )) (PreH3 : (2 <= i)) (PreH4 : (i <= 11)) (PreH5 : (2 <= a)) (PreH6 : (a < 100)) (PreH7 : (2 <= a_pre)) (PreH8 : (a_pre < 100)) (PreH9 : (0 <= num)) (PreH10 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition is_multiply_prime_safety_wit_12 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_multiply_prime_safety_wit_13 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_multiply_prime_entail_wit_1 := 
(
forall (a_pre: Z) (PreH1 : (problem_75_pre a_pre )) (PreH2 : (2 <= a_pre)) (PreH3 : (a_pre < 100)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre 2 a_pre 0 ) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 11) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre < 100) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre < 100) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + a_pre ) <= a_pre) ”
  &&  emp
) \/
(
forall (a_pre: Z) (PreH1 : (problem_75_pre a_pre )) (PreH2 : (2 <= a_pre)) (PreH3 : (a_pre < 100)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre 2 a_pre 0 ) ”
  &&  emp
).

Definition is_multiply_prime_entail_wit_1_split_goal_1 := 
forall (a_pre: Z) (PreH1 : (problem_75_pre a_pre )) (PreH2 : (2 <= a_pre)) (PreH3 : (a_pre < 100)) ,
  (mp_outer_inv a_pre 2 a_pre 0 )
.

Definition is_multiply_prime_entail_wit_2 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : ((i * i ) <= a)) (PreH2 : (mp_outer_inv a_pre i a num )) (PreH3 : (2 <= i)) (PreH4 : (i <= 11)) (PreH5 : (2 <= a)) (PreH6 : (a < 100)) (PreH7 : (2 <= a_pre)) (PreH8 : (a_pre < 100)) (PreH9 : (0 <= num)) (PreH10 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre i a num ) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (2 <= a) ” 
  &&  “ (a < 100) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre < 100) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((num + a ) <= a_pre) ”
  &&  emp
.

Definition is_multiply_prime_entail_wit_3_1 := 
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (mp_outer_inv a_pre i a num )) (PreH3 : (2 <= i)) (PreH4 : (i <= 10)) (PreH5 : (2 <= a)) (PreH6 : (a < 100)) (PreH7 : (2 <= a_pre)) (PreH8 : (a_pre < 100)) (PreH9 : (0 <= num)) (PreH10 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre (i + 1 ) a num ) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 11) ” 
  &&  “ (2 <= a) ” 
  &&  “ (a < 100) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre < 100) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((num + a ) <= a_pre) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (mp_outer_inv a_pre i a num )) (PreH3 : (2 <= i)) (PreH4 : (i <= 10)) (PreH5 : (2 <= a)) (PreH6 : (a < 100)) (PreH7 : (2 <= a_pre)) (PreH8 : (a_pre < 100)) (PreH9 : (0 <= num)) (PreH10 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre (i + 1 ) a num ) ”
  &&  emp
).

Definition is_multiply_prime_entail_wit_3_1_split_goal_1 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : ((a % ( i ) ) <> 0)) (PreH2 : (mp_outer_inv a_pre i a num )) (PreH3 : (2 <= i)) (PreH4 : (i <= 10)) (PreH5 : (2 <= a)) (PreH6 : (a < 100)) (PreH7 : (2 <= a_pre)) (PreH8 : (a_pre < 100)) (PreH9 : (0 <= num)) (PreH10 : ((num + a ) <= a_pre)) ,
  (mp_outer_inv a_pre (i + 1 ) a num )
.

Definition is_multiply_prime_entail_wit_3_2 := 
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre (i + 1 ) a num ) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 11) ” 
  &&  “ (2 <= a) ” 
  &&  “ (a < 100) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre < 100) ” 
  &&  “ (0 <= num) ” 
  &&  “ ((num + a ) <= a_pre) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre (i + 1 ) a num ) ”
  &&  emp
).

Definition is_multiply_prime_entail_wit_3_2_split_goal_1 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a <= i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  (mp_outer_inv a_pre (i + 1 ) a num )
.

Definition is_multiply_prime_entail_wit_4 := 
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (mp_outer_inv a_pre i (a ÷ i ) (num + 1 ) ) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (2 <= (a ÷ i )) ” 
  &&  “ ((a ÷ i ) < 100) ” 
  &&  “ (2 <= a_pre) ” 
  &&  “ (a_pre < 100) ” 
  &&  “ (0 <= (num + 1 )) ” 
  &&  “ (((num + 1 ) + (a ÷ i ) ) <= a_pre) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (((num + 1 ) + (a ÷ i ) ) <= a_pre) ” 
  &&  “ ((a ÷ i ) < 100) ” 
  &&  “ (2 <= (a ÷ i )) ” 
  &&  “ (mp_outer_inv a_pre i (a ÷ i ) (num + 1 ) ) ”
  &&  emp
).

Definition is_multiply_prime_entail_wit_4_split_goal_1 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  (((num + 1 ) + (a ÷ i ) ) <= a_pre)
.

Definition is_multiply_prime_entail_wit_4_split_goal_2 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  ((a ÷ i ) < 100)
.

Definition is_multiply_prime_entail_wit_4_split_goal_3 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  (2 <= (a ÷ i ))
.

Definition is_multiply_prime_entail_wit_4_split_goal_4 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (a > i)) (PreH2 : ((a % ( i ) ) = 0)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 10)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  (mp_outer_inv a_pre i (a ÷ i ) (num + 1 ) )
.

Definition is_multiply_prime_return_wit_1 := 
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (problem_75_spec_z a_pre 0 ) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (problem_75_spec_z a_pre 0 ) ”
  &&  emp
).

Definition is_multiply_prime_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num <> 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  (problem_75_spec_z a_pre 0 )
.

Definition is_multiply_prime_return_wit_2 := 
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (problem_75_spec_z a_pre 1 ) ”
  &&  emp
) \/
(
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  TT && emp 
|--
  “ (problem_75_spec_z a_pre 1 ) ”
  &&  emp
).

Definition is_multiply_prime_return_wit_2_split_goal_1 := 
forall (a_pre: Z) (i: Z) (a: Z) (num: Z) (PreH1 : (num = 2)) (PreH2 : ((i * i ) > a)) (PreH3 : (mp_outer_inv a_pre i a num )) (PreH4 : (2 <= i)) (PreH5 : (i <= 11)) (PreH6 : (2 <= a)) (PreH7 : (a < 100)) (PreH8 : (2 <= a_pre)) (PreH9 : (a_pre < 100)) (PreH10 : (0 <= num)) (PreH11 : ((num + a ) <= a_pre)) ,
  (problem_75_spec_z a_pre 1 )
.

Module Type VC_Correct.


Axiom proof_of_is_multiply_prime_safety_wit_1 : is_multiply_prime_safety_wit_1.
Axiom proof_of_is_multiply_prime_safety_wit_2 : is_multiply_prime_safety_wit_2.
Axiom proof_of_is_multiply_prime_safety_wit_3 : is_multiply_prime_safety_wit_3.
Axiom proof_of_is_multiply_prime_safety_wit_4 : is_multiply_prime_safety_wit_4.
Axiom proof_of_is_multiply_prime_safety_wit_5 : is_multiply_prime_safety_wit_5.
Axiom proof_of_is_multiply_prime_safety_wit_6 : is_multiply_prime_safety_wit_6.
Axiom proof_of_is_multiply_prime_safety_wit_7 : is_multiply_prime_safety_wit_7.
Axiom proof_of_is_multiply_prime_safety_wit_8 : is_multiply_prime_safety_wit_8.
Axiom proof_of_is_multiply_prime_safety_wit_9 : is_multiply_prime_safety_wit_9.
Axiom proof_of_is_multiply_prime_safety_wit_10 : is_multiply_prime_safety_wit_10.
Axiom proof_of_is_multiply_prime_safety_wit_11 : is_multiply_prime_safety_wit_11.
Axiom proof_of_is_multiply_prime_safety_wit_12 : is_multiply_prime_safety_wit_12.
Axiom proof_of_is_multiply_prime_safety_wit_13 : is_multiply_prime_safety_wit_13.
Axiom proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Axiom proof_of_is_multiply_prime_entail_wit_2 : is_multiply_prime_entail_wit_2.
Axiom proof_of_is_multiply_prime_entail_wit_3_1 : is_multiply_prime_entail_wit_3_1.
Axiom proof_of_is_multiply_prime_entail_wit_3_2 : is_multiply_prime_entail_wit_3_2.
Axiom proof_of_is_multiply_prime_entail_wit_4 : is_multiply_prime_entail_wit_4.
Axiom proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Axiom proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.

End VC_Correct.
