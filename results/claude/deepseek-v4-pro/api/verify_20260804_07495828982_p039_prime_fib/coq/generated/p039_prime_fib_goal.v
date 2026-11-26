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
Require Import p039_prime_fib.
Local Open Scope sac.

(*----- Function prime_fib -----*)

Definition prime_fib_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (problem_39_pre_z n_pre )) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 5)) ,
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "f2" ) )) # Int  |->_)
  **  ((( &( "f1" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prime_fib_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (problem_39_pre_z n_pre )) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 5)) ,
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "f2" ) )) # Int  |->_)
  **  ((( &( "f1" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prime_fib_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (problem_39_pre_z n_pre )) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 5)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "f2" ) )) # Int  |-> 2)
  **  ((( &( "f1" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prime_fib_safety_wit_4 := 
forall (n: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv >= n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ False ”
.

Definition prime_fib_safety_wit_5 := 
(
forall (n: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((f1v + f2v ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (f1v + f2v )) ”
) \/
(
forall (n: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((f1v + f2v ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (f1v + f2v )) ”
).

Definition prime_fib_safety_wit_5_split_goal_1 := 
forall (n: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((f1v + f2v ) <= INT_MAX) ”
.

Definition prime_fib_safety_wit_5_split_goal_2 := 
forall (n: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (f1v + f2v )) ”
.

Definition prime_fib_safety_wit_6 := 
forall (n: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f2v)
  **  ((( &( "f2" ) )) # Int  |-> (f1v + f2v ))
  **  ((( &( "m" ) )) # Int  |-> (f1v + f2v ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prime_fib_safety_wit_7 := 
forall (n: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f2v)
  **  ((( &( "f2" ) )) # Int  |-> (f1v + f2v ))
  **  ((( &( "m" ) )) # Int  |-> (f1v + f2v ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prime_fib_safety_wit_8 := 
(
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (pf_state cv f1v f2v )) (PreH3 : (2 <= wv)) (PreH4 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH5 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((wv * wv ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (wv * wv )) ”
) \/
(
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (pf_state cv f1v f2v )) (PreH3 : (2 <= wv)) (PreH4 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH5 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((wv * wv ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (wv * wv )) ”
).

Definition prime_fib_safety_wit_8_split_goal_1 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (pf_state cv f1v f2v )) (PreH3 : (2 <= wv)) (PreH4 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH5 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((wv * wv ) <= INT_MAX) ”
.

Definition prime_fib_safety_wit_8_split_goal_2 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (pf_state cv f1v f2v )) (PreH3 : (2 <= wv)) (PreH4 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH5 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((INT_MIN) <= (wv * wv )) ”
.

Definition prime_fib_safety_wit_9 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((wv * wv ) <= f1v)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f1v f2v )) (PreH4 : (2 <= wv)) (PreH5 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH6 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((f1v <> (INT_MIN)) \/ (wv <> (-1))) ” 
  &&  “ (wv <> 0) ”
.

Definition prime_fib_safety_wit_10 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((wv * wv ) <= f1v)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f1v f2v )) (PreH4 : (2 <= wv)) (PreH5 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH6 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prime_fib_safety_wit_11 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) = 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prime_fib_safety_wit_12 := 
(
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((wv + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (wv + 1 )) ”
) \/
(
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((wv + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (wv + 1 )) ”
).

Definition prime_fib_safety_wit_12_split_goal_1 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((wv + 1 ) <= INT_MAX) ”
.

Definition prime_fib_safety_wit_12_split_goal_2 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((INT_MIN) <= (wv + 1 )) ”
.

Definition prime_fib_safety_wit_13 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((wv * wv ) > f1v)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f1v f2v )) (PreH4 : (2 <= wv)) (PreH5 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH6 : (isprime = 1)) (PreH7 : (isprime = 0)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ False ”
.

Definition prime_fib_safety_wit_14 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((wv * wv ) > f1v)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f1v f2v )) (PreH4 : (2 <= wv)) (PreH5 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH6 : (isprime = 1)) (PreH7 : (isprime <> 0)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((cv + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (cv + 1 )) ”
.

Definition prime_fib_safety_wit_15 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((wv * wv ) > f1v)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f1v f2v )) (PreH4 : (2 <= wv)) (PreH5 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH6 : (isprime = 1)) (PreH7 : (isprime <> 0)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prime_fib_safety_wit_16 := 
forall (isprime: Z) (n: Z) (wv: Z) (mv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv = n)) (PreH2 : ((f1v % ( wv ) ) = 0)) (PreH3 : ((wv * wv ) <= f1v)) (PreH4 : (cv < n)) (PreH5 : (pf_state cv f1v f2v )) (PreH6 : (2 <= wv)) (PreH7 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH8 : (isprime = 1)) ,
  ((( &( "count" ) )) # Int  |-> cv)
  **  ((( &( "f1" ) )) # Int  |-> f1v)
  **  ((( &( "f2" ) )) # Int  |-> f2v)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "w" ) )) # Int  |-> wv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "isprime" ) )) # Int  |-> 0)
|--
  “ False ”
.

Definition prime_fib_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (problem_39_pre_z n_pre )) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 5)) ,
  ((( &( "m" ) )) # Int  |->_)
|--
  EX (mv: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (pf_state 0 2 (1 + 2 ) ) ”
  &&  ((( &( "m" ) )) # Int  |-> mv)
) \/
(
forall (n_pre: Z) (PreH1 : (problem_39_pre_z n_pre )) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 5)) ,
  ((( &( "m" ) )) # Int  |->_)
|--
  EX (mv: Z) ,
  “ (0 < n_pre) ” 
  &&  “ (pf_state 0 2 (1 + 2 ) ) ”
  &&  ((( &( "m" ) )) # Int  |-> mv)
).

Definition prime_fib_entail_wit_2 := 
(
forall (n: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  TT && emp 
|--
  “ (cv < n) ” 
  &&  “ (pf_state cv f2v (f1v + f2v ) ) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (((2 - 1 ) * (2 - 1 ) ) <= f2v) ” 
  &&  “ (1 = 1) ”
  &&  emp
) \/
(
forall (n: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  TT && emp 
|--
  “ (((2 - 1 ) * (2 - 1 ) ) <= f2v) ”
  &&  emp
).

Definition prime_fib_entail_wit_2_split_goal_1 := 
forall (n: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv < n)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f2v (f1v + f2v ) )) ,
  TT && emp 
|--
  “ (((2 - 1 ) * (2 - 1 ) ) <= f2v) ”
.

Definition prime_fib_entail_wit_3 := 
(
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  TT && emp 
|--
  “ (cv < n) ” 
  &&  “ (pf_state cv f1v f2v ) ” 
  &&  “ (2 <= (wv + 1 )) ” 
  &&  “ ((((wv + 1 ) - 1 ) * ((wv + 1 ) - 1 ) ) <= f1v) ” 
  &&  “ (isprime = 1) ”
  &&  emp
) \/
(
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  TT && emp 
|--
  “ ((((wv + 1 ) - 1 ) * ((wv + 1 ) - 1 ) ) <= f1v) ”
  &&  emp
).

Definition prime_fib_entail_wit_3_split_goal_1 := 
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) <> 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  TT && emp 
|--
  “ ((((wv + 1 ) - 1 ) * ((wv + 1 ) - 1 ) ) <= f1v) ”
.

Definition prime_fib_entail_wit_4_1 := 
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((wv * wv ) > f1v)) (PreH2 : (cv < n)) (PreH3 : (pf_state cv f1v f2v )) (PreH4 : (2 <= wv)) (PreH5 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH6 : (isprime = 1)) (PreH7 : (isprime = 0)) ,
  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((f1v % ( wv ) ) = 0) ” 
  &&  “ ((wv * wv ) <= f1v) ” 
  &&  “ (cv < n) ” 
  &&  “ (pf_state cv f1v f2v ) ” 
  &&  “ (2 <= wv) ” 
  &&  “ (((wv - 1 ) * (wv - 1 ) ) <= f1v) ” 
  &&  “ (isprime = 1) ”
  &&  ((( &( "isprime" ) )) # Int  |-> 0)
.

Definition prime_fib_entail_wit_4_2 := 
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((f1v % ( wv ) ) = 0)) (PreH2 : ((wv * wv ) <= f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) ,
  TT && emp 
|--
  “ ((f1v % ( wv ) ) = 0) ” 
  &&  “ ((wv * wv ) <= f1v) ” 
  &&  “ (cv < n) ” 
  &&  “ (pf_state cv f1v f2v ) ” 
  &&  “ (2 <= wv) ” 
  &&  “ (((wv - 1 ) * (wv - 1 ) ) <= f1v) ” 
  &&  “ (isprime = 1) ”
  &&  emp
.

Definition prime_fib_entail_wit_5_1 := 
(
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((cv + 1 ) <> n)) (PreH2 : ((wv * wv ) > f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) (PreH8 : (isprime <> 0)) ,
  TT && emp 
|--
  “ ((cv + 1 ) < n) ” 
  &&  “ (pf_state (cv + 1 ) f2v (f1v + f2v ) ) ”
  &&  emp
) \/
(
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((cv + 1 ) <> n)) (PreH2 : ((wv * wv ) > f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) (PreH8 : (isprime <> 0)) ,
  TT && emp 
|--
  “ (pf_state (cv + 1 ) f2v (f1v + f2v ) ) ”
  &&  emp
).

Definition prime_fib_entail_wit_5_1_split_goal_1 := 
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((cv + 1 ) <> n)) (PreH2 : ((wv * wv ) > f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) (PreH8 : (isprime <> 0)) ,
  TT && emp 
|--
  “ (pf_state (cv + 1 ) f2v (f1v + f2v ) ) ”
.

Definition prime_fib_entail_wit_5_2 := 
(
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv <> n)) (PreH2 : ((f1v % ( wv ) ) = 0)) (PreH3 : ((wv * wv ) <= f1v)) (PreH4 : (cv < n)) (PreH5 : (pf_state cv f1v f2v )) (PreH6 : (2 <= wv)) (PreH7 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH8 : (isprime = 1)) ,
  TT && emp 
|--
  “ (cv < n) ” 
  &&  “ (pf_state cv f2v (f1v + f2v ) ) ”
  &&  emp
) \/
(
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv <> n)) (PreH2 : ((f1v % ( wv ) ) = 0)) (PreH3 : ((wv * wv ) <= f1v)) (PreH4 : (cv < n)) (PreH5 : (pf_state cv f1v f2v )) (PreH6 : (2 <= wv)) (PreH7 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH8 : (isprime = 1)) ,
  TT && emp 
|--
  “ (pf_state cv f2v (f1v + f2v ) ) ”
  &&  emp
).

Definition prime_fib_entail_wit_5_2_split_goal_1 := 
forall (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : (cv <> n)) (PreH2 : ((f1v % ( wv ) ) = 0)) (PreH3 : ((wv * wv ) <= f1v)) (PreH4 : (cv < n)) (PreH5 : (pf_state cv f1v f2v )) (PreH6 : (2 <= wv)) (PreH7 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH8 : (isprime = 1)) ,
  TT && emp 
|--
  “ (pf_state cv f2v (f1v + f2v ) ) ”
.

Definition prime_fib_return_wit_1 := 
(
forall (n_pre: Z) (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((cv + 1 ) = n)) (PreH2 : ((wv * wv ) > f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) (PreH8 : (isprime <> 0)) ,
  TT && emp 
|--
  “ (prime_fib_spec n_pre f1v ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((cv + 1 ) = n)) (PreH2 : ((wv * wv ) > f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) (PreH8 : (isprime <> 0)) ,
  TT && emp 
|--
  “ (prime_fib_spec n_pre f1v ) ”
  &&  emp
).

Definition prime_fib_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (isprime: Z) (n: Z) (wv: Z) (f2v: Z) (f1v: Z) (cv: Z) (PreH1 : ((cv + 1 ) = n)) (PreH2 : ((wv * wv ) > f1v)) (PreH3 : (cv < n)) (PreH4 : (pf_state cv f1v f2v )) (PreH5 : (2 <= wv)) (PreH6 : (((wv - 1 ) * (wv - 1 ) ) <= f1v)) (PreH7 : (isprime = 1)) (PreH8 : (isprime <> 0)) ,
  TT && emp 
|--
  “ (prime_fib_spec n_pre f1v ) ”
.

Module Type VC_Correct.


Axiom proof_of_prime_fib_safety_wit_1 : prime_fib_safety_wit_1.
Axiom proof_of_prime_fib_safety_wit_2 : prime_fib_safety_wit_2.
Axiom proof_of_prime_fib_safety_wit_3 : prime_fib_safety_wit_3.
Axiom proof_of_prime_fib_safety_wit_4 : prime_fib_safety_wit_4.
Axiom proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Axiom proof_of_prime_fib_safety_wit_6 : prime_fib_safety_wit_6.
Axiom proof_of_prime_fib_safety_wit_7 : prime_fib_safety_wit_7.
Axiom proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Axiom proof_of_prime_fib_safety_wit_9 : prime_fib_safety_wit_9.
Axiom proof_of_prime_fib_safety_wit_10 : prime_fib_safety_wit_10.
Axiom proof_of_prime_fib_safety_wit_11 : prime_fib_safety_wit_11.
Axiom proof_of_prime_fib_safety_wit_12 : prime_fib_safety_wit_12.
Axiom proof_of_prime_fib_safety_wit_13 : prime_fib_safety_wit_13.
Axiom proof_of_prime_fib_safety_wit_14 : prime_fib_safety_wit_14.
Axiom proof_of_prime_fib_safety_wit_15 : prime_fib_safety_wit_15.
Axiom proof_of_prime_fib_safety_wit_16 : prime_fib_safety_wit_16.
Axiom proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Axiom proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Axiom proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Axiom proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Axiom proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Axiom proof_of_prime_fib_entail_wit_5_1 : prime_fib_entail_wit_5_1.
Axiom proof_of_prime_fib_entail_wit_5_2 : prime_fib_entail_wit_5_2.
Axiom proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.

End VC_Correct.
