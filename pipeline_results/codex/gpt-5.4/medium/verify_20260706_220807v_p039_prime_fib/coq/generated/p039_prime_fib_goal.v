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
Require Import SimpleC.EE.CAV.verify_20260706_220807v_p039_prime_fib.p039_prime_fib_lib.
Local Open Scope sac.

(*----- Function p039_prime_fib -----*)

Definition p039_prime_fib_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 10)) ,
  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "f2" ) )) # Int  |->_)
  **  ((( &( "f1" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p039_prime_fib_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 10)) ,
  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "f2" ) )) # Int  |->_)
  **  ((( &( "f1" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p039_prime_fib_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 10)) ,
  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "f2" ) )) # Int  |-> 2)
  **  ((( &( "f1" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p039_prime_fib_safety_wit_4 := 
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count >= n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ False ”
.

Definition p039_prime_fib_safety_wit_5 := 
(
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((f1 + f2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (f1 + f2 )) ”
) \/
(
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((f1 + f2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (f1 + f2 )) ”
).

Definition p039_prime_fib_safety_wit_5_split_goal_1 := 
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((f1 + f2 ) <= INT_MAX) ”
.

Definition p039_prime_fib_safety_wit_5_split_goal_2 := 
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= (f1 + f2 )) ”
.

Definition p039_prime_fib_safety_wit_6 := 
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f2)
  **  ((( &( "f2" ) )) # Int  |-> (f1 + f2 ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |-> (f1 + f2 ))
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p039_prime_fib_safety_wit_7 := 
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k)))) (PreH7 : (f2 = (Fib ((k + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f2)
  **  ((( &( "f2" ) )) # Int  |-> (f1 + f2 ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "m" ) )) # Int  |-> (f1 + f2 ))
  **  ((( &( "isprime" ) )) # Int  |-> 1)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p039_prime_fib_safety_wit_8 := 
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (2 <= k)) (PreH2 : (k <= 42)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10)) (PreH5 : (f1 = (Fib ((k + 1 ))))) (PreH6 : (f2 = (Fib ((k + 2 ))))) (PreH7 : (m = (Fib ((k + 2 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) (PreH10 : (isprime = 1)) (PreH11 : (2 <= w)) (PreH12 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((w * w ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (w * w )) ”
) \/
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (2 <= k)) (PreH2 : (k <= 42)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10)) (PreH5 : (f1 = (Fib ((k + 1 ))))) (PreH6 : (f2 = (Fib ((k + 2 ))))) (PreH7 : (m = (Fib ((k + 2 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) (PreH10 : (isprime = 1)) (PreH11 : (2 <= w)) (PreH12 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((w * w ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (w * w )) ”
).

Definition p039_prime_fib_safety_wit_8_split_goal_1 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (2 <= k)) (PreH2 : (k <= 42)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10)) (PreH5 : (f1 = (Fib ((k + 1 ))))) (PreH6 : (f2 = (Fib ((k + 2 ))))) (PreH7 : (m = (Fib ((k + 2 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) (PreH10 : (isprime = 1)) (PreH11 : (2 <= w)) (PreH12 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((w * w ) <= INT_MAX) ”
.

Definition p039_prime_fib_safety_wit_8_split_goal_2 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (2 <= k)) (PreH2 : (k <= 42)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10)) (PreH5 : (f1 = (Fib ((k + 1 ))))) (PreH6 : (f2 = (Fib ((k + 2 ))))) (PreH7 : (m = (Fib ((k + 2 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k)))) (PreH9 : (count < n_pre)) (PreH10 : (isprime = 1)) (PreH11 : (2 <= w)) (PreH12 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((INT_MIN) <= (w * w )) ”
.

Definition p039_prime_fib_safety_wit_9 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((w * w ) <= f1)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib ((k + 1 ))))) (PreH7 : (f2 = (Fib ((k + 2 ))))) (PreH8 : (m = (Fib ((k + 2 ))))) (PreH9 : (count = (PrimeFibCountUpTo (k)))) (PreH10 : (count < n_pre)) (PreH11 : (isprime = 1)) (PreH12 : (2 <= w)) (PreH13 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((f1 <> (INT_MIN)) \/ (w <> (-1))) ” 
  &&  “ (w <> 0) ”
.

Definition p039_prime_fib_safety_wit_10 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((w * w ) <= f1)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib ((k + 1 ))))) (PreH7 : (f2 = (Fib ((k + 2 ))))) (PreH8 : (m = (Fib ((k + 2 ))))) (PreH9 : (count = (PrimeFibCountUpTo (k)))) (PreH10 : (count < n_pre)) (PreH11 : (isprime = 1)) (PreH12 : (2 <= w)) (PreH13 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p039_prime_fib_safety_wit_11 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) = 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p039_prime_fib_safety_wit_12 := 
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((w + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (w + 1 )) ”
) \/
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((w + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (w + 1 )) ”
).

Definition p039_prime_fib_safety_wit_12_split_goal_1 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((w + 1 ) <= INT_MAX) ”
.

Definition p039_prime_fib_safety_wit_12_split_goal_2 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((INT_MIN) <= (w + 1 )) ”
.

Definition p039_prime_fib_safety_wit_13 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p039_prime_fib_safety_wit_14 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((w * w ) > f1)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib ((k + 1 ))))) (PreH7 : (f2 = (Fib ((k + 2 ))))) (PreH8 : (m = (Fib ((k + 2 ))))) (PreH9 : (count = (PrimeFibCountUpTo (k)))) (PreH10 : (count < n_pre)) (PreH11 : (isprime = 1)) (PreH12 : (2 <= w)) (PreH13 : (NoDivisorBelow f1 w )) (PreH14 : (isprime = 0)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ False ”
.

Definition p039_prime_fib_safety_wit_15 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((w * w ) > f1)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib ((k + 1 ))))) (PreH7 : (f2 = (Fib ((k + 2 ))))) (PreH8 : (m = (Fib ((k + 2 ))))) (PreH9 : (count = (PrimeFibCountUpTo (k)))) (PreH10 : (count < n_pre)) (PreH11 : (isprime = 1)) (PreH12 : (2 <= w)) (PreH13 : (NoDivisorBelow f1 w )) (PreH14 : (isprime <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p039_prime_fib_safety_wit_16 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((w * w ) > f1)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib ((k + 1 ))))) (PreH7 : (f2 = (Fib ((k + 2 ))))) (PreH8 : (m = (Fib ((k + 2 ))))) (PreH9 : (count = (PrimeFibCountUpTo (k)))) (PreH10 : (count < n_pre)) (PreH11 : (isprime = 1)) (PreH12 : (2 <= w)) (PreH13 : (NoDivisorBelow f1 w )) (PreH14 : (isprime <> 0)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p039_prime_fib_safety_wit_17 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : (count = n_pre)) (PreH2 : ((f1 % ( w ) ) = 0)) (PreH3 : ((w * w ) <= f1)) (PreH4 : (2 <= k)) (PreH5 : (k <= 42)) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10)) (PreH8 : (f1 = (Fib ((k + 1 ))))) (PreH9 : (f2 = (Fib ((k + 2 ))))) (PreH10 : (m = (Fib ((k + 2 ))))) (PreH11 : (count = (PrimeFibCountUpTo (k)))) (PreH12 : (count < n_pre)) (PreH13 : (isprime = 1)) (PreH14 : (2 <= w)) (PreH15 : (NoDivisorBelow f1 w )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "f1" ) )) # Int  |-> f1)
  **  ((( &( "f2" ) )) # Int  |-> f2)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "isprime" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  “ False ”
.

Definition p039_prime_fib_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 10)) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (1 = (Fib (k))) ” 
  &&  “ (2 = (Fib ((k + 1 )))) ” 
  &&  “ (0 = (PrimeFibCountUpTo (k))) ” 
  &&  “ (0 < n_pre) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= 10)) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (1 = (Fib (k))) ” 
  &&  “ (2 = (Fib ((k + 1 )))) ” 
  &&  “ (0 = (PrimeFibCountUpTo (k))) ” 
  &&  “ (0 < n_pre) ”
  &&  emp
).

Definition p039_prime_fib_entail_wit_2 := 
(
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k_2)) (PreH3 : (k_2 <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k_2)))) (PreH7 : (f2 = (Fib ((k_2 + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k_2)))) (PreH9 : (count < n_pre)) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f2 = (Fib ((k + 1 )))) ” 
  &&  “ ((f1 + f2 ) = (Fib ((k + 2 )))) ” 
  &&  “ ((f1 + f2 ) = (Fib ((k + 2 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (NoDivisorBelow f2 2 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : (count < n_pre)) (PreH2 : (2 <= k_2)) (PreH3 : (k_2 <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib (k_2)))) (PreH7 : (f2 = (Fib ((k_2 + 1 ))))) (PreH8 : (count = (PrimeFibCountUpTo (k_2)))) (PreH9 : (count < n_pre)) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f2 = (Fib ((k + 1 )))) ” 
  &&  “ ((f1 + f2 ) = (Fib ((k + 2 )))) ” 
  &&  “ ((f1 + f2 ) = (Fib ((k + 2 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (NoDivisorBelow f2 2 ) ”
  &&  emp
).

Definition p039_prime_fib_entail_wit_3 := 
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k_2)) (PreH4 : (k_2 <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k_2 + 1 ))))) (PreH8 : (f2 = (Fib ((k_2 + 2 ))))) (PreH9 : (m = (Fib ((k_2 + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k_2)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib ((k + 1 )))) ” 
  &&  “ (f2 = (Fib ((k + 2 )))) ” 
  &&  “ (m = (Fib ((k + 2 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ” 
  &&  “ (isprime = 1) ” 
  &&  “ (2 <= (w + 1 )) ” 
  &&  “ (NoDivisorBelow f1 (w + 1 ) ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : ((f1 % ( w ) ) <> 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k_2)) (PreH4 : (k_2 <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k_2 + 1 ))))) (PreH8 : (f2 = (Fib ((k_2 + 2 ))))) (PreH9 : (m = (Fib ((k_2 + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k_2)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib ((k + 1 )))) ” 
  &&  “ (f2 = (Fib ((k + 2 )))) ” 
  &&  “ (m = (Fib ((k + 2 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ” 
  &&  “ (isprime = 1) ” 
  &&  “ (2 <= (w + 1 )) ” 
  &&  “ (NoDivisorBelow f1 (w + 1 ) ) ”
  &&  emp
).

Definition p039_prime_fib_entail_wit_4_1 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((w * w ) > f1)) (PreH2 : (2 <= k)) (PreH3 : (k <= 42)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10)) (PreH6 : (f1 = (Fib ((k + 1 ))))) (PreH7 : (f2 = (Fib ((k + 2 ))))) (PreH8 : (m = (Fib ((k + 2 ))))) (PreH9 : (count = (PrimeFibCountUpTo (k)))) (PreH10 : (count < n_pre)) (PreH11 : (isprime = 1)) (PreH12 : (2 <= w)) (PreH13 : (NoDivisorBelow f1 w )) (PreH14 : (isprime = 0)) ,
  ((( &( "isprime" ) )) # Int  |-> isprime)
|--
  “ ((f1 % ( w ) ) = 0) ” 
  &&  “ ((w * w ) <= f1) ” 
  &&  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib ((k + 1 )))) ” 
  &&  “ (f2 = (Fib ((k + 2 )))) ” 
  &&  “ (m = (Fib ((k + 2 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ” 
  &&  “ (isprime = 1) ” 
  &&  “ (2 <= w) ” 
  &&  “ (NoDivisorBelow f1 w ) ”
  &&  ((( &( "isprime" ) )) # Int  |-> 0)
.

Definition p039_prime_fib_entail_wit_4_2 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((f1 % ( w ) ) = 0)) (PreH2 : ((w * w ) <= f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) ,
  TT && emp 
|--
  “ ((f1 % ( w ) ) = 0) ” 
  &&  “ ((w * w ) <= f1) ” 
  &&  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib ((k + 1 )))) ” 
  &&  “ (f2 = (Fib ((k + 2 )))) ” 
  &&  “ (m = (Fib ((k + 2 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ” 
  &&  “ (isprime = 1) ” 
  &&  “ (2 <= w) ” 
  &&  “ (NoDivisorBelow f1 w ) ”
  &&  emp
.

Definition p039_prime_fib_entail_wit_5_1 := 
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : ((count + 1 ) <> n_pre)) (PreH2 : ((w * w ) > f1)) (PreH3 : (2 <= k_2)) (PreH4 : (k_2 <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k_2 + 1 ))))) (PreH8 : (f2 = (Fib ((k_2 + 2 ))))) (PreH9 : (m = (Fib ((k_2 + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k_2)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) (PreH15 : (isprime <> 0)) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "isprime" ) )) # Int  |-> isprime)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib (k))) ” 
  &&  “ (f2 = (Fib ((k + 1 )))) ” 
  &&  “ ((count + 1 ) = (PrimeFibCountUpTo (k))) ” 
  &&  “ ((count + 1 ) < n_pre) ”
  &&  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
) \/
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : ((count + 1 ) <> n_pre)) (PreH2 : ((w * w ) > f1)) (PreH3 : (2 <= k_2)) (PreH4 : (k_2 <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k_2 + 1 ))))) (PreH8 : (f2 = (Fib ((k_2 + 2 ))))) (PreH9 : (m = (Fib ((k_2 + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k_2)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) (PreH15 : (isprime <> 0)) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib (k))) ” 
  &&  “ (f2 = (Fib ((k + 1 )))) ” 
  &&  “ ((count + 1 ) = (PrimeFibCountUpTo (k))) ” 
  &&  “ ((count + 1 ) < n_pre) ”
  &&  emp
).

Definition p039_prime_fib_entail_wit_5_2 := 
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : (count <> n_pre)) (PreH2 : ((f1 % ( w ) ) = 0)) (PreH3 : ((w * w ) <= f1)) (PreH4 : (2 <= k_2)) (PreH5 : (k_2 <= 42)) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10)) (PreH8 : (f1 = (Fib ((k_2 + 1 ))))) (PreH9 : (f2 = (Fib ((k_2 + 2 ))))) (PreH10 : (m = (Fib ((k_2 + 2 ))))) (PreH11 : (count = (PrimeFibCountUpTo (k_2)))) (PreH12 : (count < n_pre)) (PreH13 : (isprime = 1)) (PreH14 : (2 <= w)) (PreH15 : (NoDivisorBelow f1 w )) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "isprime" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> w)
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib (k))) ” 
  &&  “ (f2 = (Fib ((k + 1 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ”
  &&  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "isprime" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
) \/
(
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k_2: Z) (PreH1 : (count <> n_pre)) (PreH2 : ((f1 % ( w ) ) = 0)) (PreH3 : ((w * w ) <= f1)) (PreH4 : (2 <= k_2)) (PreH5 : (k_2 <= 42)) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10)) (PreH8 : (f1 = (Fib ((k_2 + 1 ))))) (PreH9 : (f2 = (Fib ((k_2 + 2 ))))) (PreH10 : (m = (Fib ((k_2 + 2 ))))) (PreH11 : (count = (PrimeFibCountUpTo (k_2)))) (PreH12 : (count < n_pre)) (PreH13 : (isprime = 1)) (PreH14 : (2 <= w)) (PreH15 : (NoDivisorBelow f1 w )) ,
  TT && emp 
|--
  EX (k: Z) ,
  “ (2 <= k) ” 
  &&  “ (k <= 42) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (f1 = (Fib (k))) ” 
  &&  “ (f2 = (Fib ((k + 1 )))) ” 
  &&  “ (count = (PrimeFibCountUpTo (k))) ” 
  &&  “ (count < n_pre) ”
  &&  emp
).

Definition p039_prime_fib_return_wit_1 := 
forall (n_pre: Z) (w: Z) (isprime: Z) (count: Z) (m: Z) (f2: Z) (f1: Z) (k: Z) (PreH1 : ((count + 1 ) = n_pre)) (PreH2 : ((w * w ) > f1)) (PreH3 : (2 <= k)) (PreH4 : (k <= 42)) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10)) (PreH7 : (f1 = (Fib ((k + 1 ))))) (PreH8 : (f2 = (Fib ((k + 2 ))))) (PreH9 : (m = (Fib ((k + 2 ))))) (PreH10 : (count = (PrimeFibCountUpTo (k)))) (PreH11 : (count < n_pre)) (PreH12 : (isprime = 1)) (PreH13 : (2 <= w)) (PreH14 : (NoDivisorBelow f1 w )) (PreH15 : (isprime <> 0)) ,
  TT && emp 
|--
  (“ (n_pre = 1) ” 
  &&  “ (f1 = 2) ”
  &&  emp)
  ||
  (“ (n_pre = 2) ” 
  &&  “ (f1 = 3) ”
  &&  emp)
  ||
  (“ (n_pre = 3) ” 
  &&  “ (f1 = 5) ”
  &&  emp)
  ||
  (“ (n_pre = 4) ” 
  &&  “ (f1 = 13) ”
  &&  emp)
  ||
  (“ (n_pre = 5) ” 
  &&  “ (f1 = 89) ”
  &&  emp)
  ||
  (“ (n_pre = 6) ” 
  &&  “ (f1 = 233) ”
  &&  emp)
  ||
  (“ (n_pre = 7) ” 
  &&  “ (f1 = 1597) ”
  &&  emp)
  ||
  (“ (n_pre = 8) ” 
  &&  “ (f1 = 28657) ”
  &&  emp)
  ||
  (“ (n_pre = 9) ” 
  &&  “ (f1 = 514229) ”
  &&  emp)
  ||
  (“ (n_pre = 10) ” 
  &&  “ (f1 = 433494437) ”
  &&  emp)
.

Module Type VC_Correct.


Axiom proof_of_p039_prime_fib_safety_wit_1 : p039_prime_fib_safety_wit_1.
Axiom proof_of_p039_prime_fib_safety_wit_2 : p039_prime_fib_safety_wit_2.
Axiom proof_of_p039_prime_fib_safety_wit_3 : p039_prime_fib_safety_wit_3.
Axiom proof_of_p039_prime_fib_safety_wit_4 : p039_prime_fib_safety_wit_4.
Axiom proof_of_p039_prime_fib_safety_wit_5 : p039_prime_fib_safety_wit_5.
Axiom proof_of_p039_prime_fib_safety_wit_6 : p039_prime_fib_safety_wit_6.
Axiom proof_of_p039_prime_fib_safety_wit_7 : p039_prime_fib_safety_wit_7.
Axiom proof_of_p039_prime_fib_safety_wit_8 : p039_prime_fib_safety_wit_8.
Axiom proof_of_p039_prime_fib_safety_wit_9 : p039_prime_fib_safety_wit_9.
Axiom proof_of_p039_prime_fib_safety_wit_10 : p039_prime_fib_safety_wit_10.
Axiom proof_of_p039_prime_fib_safety_wit_11 : p039_prime_fib_safety_wit_11.
Axiom proof_of_p039_prime_fib_safety_wit_12 : p039_prime_fib_safety_wit_12.
Axiom proof_of_p039_prime_fib_safety_wit_13 : p039_prime_fib_safety_wit_13.
Axiom proof_of_p039_prime_fib_safety_wit_14 : p039_prime_fib_safety_wit_14.
Axiom proof_of_p039_prime_fib_safety_wit_15 : p039_prime_fib_safety_wit_15.
Axiom proof_of_p039_prime_fib_safety_wit_16 : p039_prime_fib_safety_wit_16.
Axiom proof_of_p039_prime_fib_safety_wit_17 : p039_prime_fib_safety_wit_17.
Axiom proof_of_p039_prime_fib_entail_wit_1 : p039_prime_fib_entail_wit_1.
Axiom proof_of_p039_prime_fib_entail_wit_2 : p039_prime_fib_entail_wit_2.
Axiom proof_of_p039_prime_fib_entail_wit_3 : p039_prime_fib_entail_wit_3.
Axiom proof_of_p039_prime_fib_entail_wit_4_1 : p039_prime_fib_entail_wit_4_1.
Axiom proof_of_p039_prime_fib_entail_wit_4_2 : p039_prime_fib_entail_wit_4_2.
Axiom proof_of_p039_prime_fib_entail_wit_5_1 : p039_prime_fib_entail_wit_5_1.
Axiom proof_of_p039_prime_fib_entail_wit_5_2 : p039_prime_fib_entail_wit_5_2.
Axiom proof_of_p039_prime_fib_return_wit_1 : p039_prime_fib_return_wit_1.

End VC_Correct.
