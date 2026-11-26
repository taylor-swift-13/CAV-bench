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
Require Import SimpleC.EE.CAV.verify_20260706_04075825546_p036_fizz_buzz.p036_fizz_buzz_lib.
Local Open Scope sac.

(*----- Function fizz_buzz -----*)

Definition fizz_buzz_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_4 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (cur = 0)) (PreH7 : (count = (fizzbuzz_upto (i)))) (PreH8 : (0 <= count)) (PreH9 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i <> (INT_MIN)) \/ (11 <> (-1))) ” 
  &&  “ (11 <> 0) ”
.

Definition fizz_buzz_safety_wit_5 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (cur = 0)) (PreH7 : (count = (fizzbuzz_upto (i)))) (PreH8 : (0 <= count)) (PreH9 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (11 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 11) ”
.

Definition fizz_buzz_safety_wit_6 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (cur = 0)) (PreH7 : (count = (fizzbuzz_upto (i)))) (PreH8 : (0 <= count)) (PreH9 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_7 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= count)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= cur)) (PreH9 : (cur <= i)) (PreH10 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH11 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_8 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur > 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition fizz_buzz_safety_wit_9 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur > 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition fizz_buzz_safety_wit_10 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur > 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition fizz_buzz_safety_wit_11 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
).

Definition fizz_buzz_safety_wit_11_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((count + 1 ) <= INT_MAX) ”
.

Definition fizz_buzz_safety_wit_11_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition fizz_buzz_safety_wit_12 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fizz_buzz_safety_wit_13 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition fizz_buzz_safety_wit_14 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition fizz_buzz_safety_wit_15 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition fizz_buzz_safety_wit_16 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition fizz_buzz_safety_wit_17 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (cur = 0)) (PreH8 : (count = (fizzbuzz_upto (i)))) (PreH9 : (0 <= count)) (PreH10 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i <> (INT_MIN)) \/ (13 <> (-1))) ” 
  &&  “ (13 <> 0) ”
.

Definition fizz_buzz_safety_wit_18 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (cur = 0)) (PreH8 : (count = (fizzbuzz_upto (i)))) (PreH9 : (0 <= count)) (PreH10 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (13 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 13) ”
.

Definition fizz_buzz_safety_wit_19 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (cur = 0)) (PreH8 : (count = (fizzbuzz_upto (i)))) (PreH9 : (0 <= count)) (PreH10 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_20 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= count)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : ((i % ( 11 ) ) <> 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fizz_buzz_safety_wit_21 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur > 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition fizz_buzz_safety_wit_22 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur > 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition fizz_buzz_safety_wit_23 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur > 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition fizz_buzz_safety_wit_24 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
).

Definition fizz_buzz_safety_wit_24_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((count + 1 ) <= INT_MAX) ”
.

Definition fizz_buzz_safety_wit_24_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition fizz_buzz_safety_wit_25 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fizz_buzz_safety_wit_26 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition fizz_buzz_safety_wit_27 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition fizz_buzz_safety_wit_28 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((cur <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition fizz_buzz_safety_wit_29 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition fizz_buzz_safety_wit_30 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fizz_buzz_safety_wit_31 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "cur" ) )) # Int  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fizz_buzz_safety_wit_32 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fizz_buzz_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = (fizzbuzz_upto (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (0 * 0 )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  TT && emp 
|--
  “ (0 = (fizzbuzz_upto (0))) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  TT && emp 
|--
  “ (0 = (fizzbuzz_upto (0))) ”
.

Definition fizz_buzz_entail_wit_2 := 
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (cur = 0)) (PreH8 : (count = (fizzbuzz_upto (i)))) (PreH9 : (0 <= count)) (PreH10 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ ((count + (count_digit7 (i)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((count + (count_digit7 (i)) ) <= (i * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (cur = 0)) (PreH8 : (count = (fizzbuzz_upto (i)))) (PreH9 : (0 <= count)) (PreH10 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 (i)) ) <= (i * (i + 1 ) )) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (cur = 0)) (PreH8 : (count = (fizzbuzz_upto (i)))) (PreH9 : (0 <= count)) (PreH10 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 (i)) ) <= (i * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_3_1 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= (cur ÷ 10 )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ” 
  &&  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ (0 <= (cur ÷ 10 )) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_3_1_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_3_1_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ”
.

Definition fizz_buzz_entail_wit_3_1_split_goal_3 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((cur ÷ 10 ) <= i) ”
.

Definition fizz_buzz_entail_wit_3_1_split_goal_4 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= (cur ÷ 10 )) ”
.

Definition fizz_buzz_entail_wit_3_2 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= (cur ÷ 10 )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ” 
  &&  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ (0 <= (cur ÷ 10 )) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_3_2_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_3_2_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ”
.

Definition fizz_buzz_entail_wit_3_2_split_goal_3 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((cur ÷ 10 ) <= i) ”
.

Definition fizz_buzz_entail_wit_3_2_split_goal_4 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 11 ) ) = 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= (cur ÷ 10 )) ”
.

Definition fizz_buzz_entail_wit_4 := 
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) = 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ ((i % ( 11 ) ) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ ((count + (count_digit7 (i)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((count + (count_digit7 (i)) ) <= (i * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) = 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 (i)) ) <= (i * (i + 1 ) )) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_4_split_goal_1 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) = 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 (i)) ) <= (i * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_5_1 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ ((i % ( 11 ) ) <> 0) ” 
  &&  “ (0 <= (cur ÷ 10 )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ” 
  &&  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ (0 <= (cur ÷ 10 )) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_5_1_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_5_1_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (((count + 1 ) + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ”
.

Definition fizz_buzz_entail_wit_5_1_split_goal_3 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((cur ÷ 10 ) <= i) ”
.

Definition fizz_buzz_entail_wit_5_1_split_goal_4 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) = 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= (cur ÷ 10 )) ”
.

Definition fizz_buzz_entail_wit_5_2 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ ((i % ( 11 ) ) <> 0) ” 
  &&  “ (0 <= (cur ÷ 10 )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ” 
  &&  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ” 
  &&  “ ((cur ÷ 10 ) <= i) ” 
  &&  “ (0 <= (cur ÷ 10 )) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_5_2_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) <= (i * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_5_2_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((count + (count_digit7 ((cur ÷ 10 ))) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) )) ”
.

Definition fizz_buzz_entail_wit_5_2_split_goal_3 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ ((cur ÷ 10 ) <= i) ”
.

Definition fizz_buzz_entail_wit_5_2_split_goal_4 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : ((cur % ( 10 ) ) <> 7)) (PreH2 : (cur > 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 46340)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : ((i % ( 13 ) ) = 0)) (PreH10 : ((i % ( 11 ) ) <> 0)) (PreH11 : (0 <= cur)) (PreH12 : (cur <= i)) (PreH13 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH14 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= (cur ÷ 10 )) ”
.

Definition fizz_buzz_entail_wit_6_1 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (cur = 0) ” 
  &&  “ (count = (fizzbuzz_upto ((i + 1 )))) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= ((i + 1 ) * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (count <= ((i + 1 ) * (i + 1 ) )) ” 
  &&  “ (count = (fizzbuzz_upto ((i + 1 )))) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_6_1_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (count <= ((i + 1 ) * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_6_1_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 11 ) ) = 0)) (PreH9 : (0 <= cur)) (PreH10 : (cur <= i)) (PreH11 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH12 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (count = (fizzbuzz_upto ((i + 1 )))) ”
.

Definition fizz_buzz_entail_wit_6_2 := 
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (cur = 0) ” 
  &&  “ (count = (fizzbuzz_upto ((i + 1 )))) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= ((i + 1 ) * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (count <= ((i + 1 ) * (i + 1 ) )) ” 
  &&  “ (count = (fizzbuzz_upto ((i + 1 )))) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_6_2_split_goal_1 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (count <= ((i + 1 ) * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_6_2_split_goal_2 := 
forall (n_pre: Z) (cur: Z) (count: Z) (i: Z) (PreH1 : (cur <= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (i < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : ((i % ( 13 ) ) = 0)) (PreH9 : ((i % ( 11 ) ) <> 0)) (PreH10 : (0 <= cur)) (PreH11 : (cur <= i)) (PreH12 : ((count + (count_digit7 (cur)) ) = ((fizzbuzz_upto (i)) + (count_digit7 (i)) ))) (PreH13 : ((count + (count_digit7 (cur)) ) <= (i * (i + 1 ) ))) ,
  TT && emp 
|--
  “ (count = (fizzbuzz_upto ((i + 1 )))) ”
.

Definition fizz_buzz_entail_wit_6_3 := 
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 46340) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (cur = 0) ” 
  &&  “ (count = (fizzbuzz_upto ((i + 1 )))) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= ((i + 1 ) * (i + 1 ) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (count <= ((i + 1 ) * (i + 1 ) )) ” 
  &&  “ (count = (fizzbuzz_upto ((i + 1 )))) ”
  &&  emp
).

Definition fizz_buzz_entail_wit_6_3_split_goal_1 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (count <= ((i + 1 ) * (i + 1 ) )) ”
.

Definition fizz_buzz_entail_wit_6_3_split_goal_2 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 46340)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (cur = 0)) (PreH9 : (count = (fizzbuzz_upto (i)))) (PreH10 : (0 <= count)) (PreH11 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (count = (fizzbuzz_upto ((i + 1 )))) ”
.

Definition fizz_buzz_return_wit_1 := 
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (cur = 0)) (PreH7 : (count = (fizzbuzz_upto (i)))) (PreH8 : (0 <= count)) (PreH9 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (problem_36_spec_z n_pre count ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (cur = 0)) (PreH7 : (count = (fizzbuzz_upto (i)))) (PreH8 : (0 <= count)) (PreH9 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (problem_36_spec_z n_pre count ) ”
  &&  emp
).

Definition fizz_buzz_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (count: Z) (cur: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 46340)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (cur = 0)) (PreH7 : (count = (fizzbuzz_upto (i)))) (PreH8 : (0 <= count)) (PreH9 : (count <= (i * i ))) ,
  TT && emp 
|--
  “ (problem_36_spec_z n_pre count ) ”
.

Module Type VC_Correct.


Axiom proof_of_fizz_buzz_safety_wit_1 : fizz_buzz_safety_wit_1.
Axiom proof_of_fizz_buzz_safety_wit_2 : fizz_buzz_safety_wit_2.
Axiom proof_of_fizz_buzz_safety_wit_3 : fizz_buzz_safety_wit_3.
Axiom proof_of_fizz_buzz_safety_wit_4 : fizz_buzz_safety_wit_4.
Axiom proof_of_fizz_buzz_safety_wit_5 : fizz_buzz_safety_wit_5.
Axiom proof_of_fizz_buzz_safety_wit_6 : fizz_buzz_safety_wit_6.
Axiom proof_of_fizz_buzz_safety_wit_7 : fizz_buzz_safety_wit_7.
Axiom proof_of_fizz_buzz_safety_wit_8 : fizz_buzz_safety_wit_8.
Axiom proof_of_fizz_buzz_safety_wit_9 : fizz_buzz_safety_wit_9.
Axiom proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Axiom proof_of_fizz_buzz_safety_wit_11 : fizz_buzz_safety_wit_11.
Axiom proof_of_fizz_buzz_safety_wit_12 : fizz_buzz_safety_wit_12.
Axiom proof_of_fizz_buzz_safety_wit_13 : fizz_buzz_safety_wit_13.
Axiom proof_of_fizz_buzz_safety_wit_14 : fizz_buzz_safety_wit_14.
Axiom proof_of_fizz_buzz_safety_wit_15 : fizz_buzz_safety_wit_15.
Axiom proof_of_fizz_buzz_safety_wit_16 : fizz_buzz_safety_wit_16.
Axiom proof_of_fizz_buzz_safety_wit_17 : fizz_buzz_safety_wit_17.
Axiom proof_of_fizz_buzz_safety_wit_18 : fizz_buzz_safety_wit_18.
Axiom proof_of_fizz_buzz_safety_wit_19 : fizz_buzz_safety_wit_19.
Axiom proof_of_fizz_buzz_safety_wit_20 : fizz_buzz_safety_wit_20.
Axiom proof_of_fizz_buzz_safety_wit_21 : fizz_buzz_safety_wit_21.
Axiom proof_of_fizz_buzz_safety_wit_22 : fizz_buzz_safety_wit_22.
Axiom proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Axiom proof_of_fizz_buzz_safety_wit_24 : fizz_buzz_safety_wit_24.
Axiom proof_of_fizz_buzz_safety_wit_25 : fizz_buzz_safety_wit_25.
Axiom proof_of_fizz_buzz_safety_wit_26 : fizz_buzz_safety_wit_26.
Axiom proof_of_fizz_buzz_safety_wit_27 : fizz_buzz_safety_wit_27.
Axiom proof_of_fizz_buzz_safety_wit_28 : fizz_buzz_safety_wit_28.
Axiom proof_of_fizz_buzz_safety_wit_29 : fizz_buzz_safety_wit_29.
Axiom proof_of_fizz_buzz_safety_wit_30 : fizz_buzz_safety_wit_30.
Axiom proof_of_fizz_buzz_safety_wit_31 : fizz_buzz_safety_wit_31.
Axiom proof_of_fizz_buzz_safety_wit_32 : fizz_buzz_safety_wit_32.
Axiom proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Axiom proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Axiom proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Axiom proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Axiom proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Axiom proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Axiom proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Axiom proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Axiom proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Axiom proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Axiom proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.

End VC_Correct.
