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
Require Import p036_fizz_buzz.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p036_fizz_buzz -----*)

Definition p036_fizz_buzz_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH2 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH2 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_3 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (n_pre < 0)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ False ”
.

Definition p036_fizz_buzz_safety_wit_4 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (n_pre < 0)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ False ”
.

Definition p036_fizz_buzz_safety_wit_5 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (n_pre < 0)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ False ”
.

Definition p036_fizz_buzz_safety_wit_6 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i <> (INT_MIN)) \/ (11 <> (-1))) ” 
  &&  “ (11 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_7 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i <> (INT_MIN)) \/ (11 <> (-1))) ” 
  &&  “ (11 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_8 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (11 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 11) ”
.

Definition p036_fizz_buzz_safety_wit_9 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (11 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 11) ”
.

Definition p036_fizz_buzz_safety_wit_10 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_11 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_12 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i <> (INT_MIN)) \/ (13 <> (-1))) ” 
  &&  “ (13 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_13 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i <> (INT_MIN)) \/ (13 <> (-1))) ” 
  &&  “ (13 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_14 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (13 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 13) ”
.

Definition p036_fizz_buzz_safety_wit_15 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (13 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 13) ”
.

Definition p036_fizz_buzz_safety_wit_16 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_17 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_18 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH2 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((i % ( 11 ) ) = 0)) (PreH6 : (0 <= q)) (PreH7 : (q <= i)) (PreH8 : (0 <= count)) (PreH9 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_19 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH2 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((i % ( 13 ) ) = 0)) (PreH6 : (0 <= q)) (PreH7 : (q <= i)) (PreH8 : (0 <= count)) (PreH9 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p036_fizz_buzz_safety_wit_20 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q > 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 13 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((q <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_21 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q > 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 11 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((q <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_22 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q > 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 11 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p036_fizz_buzz_safety_wit_23 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q > 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 13 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p036_fizz_buzz_safety_wit_24 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q > 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 11 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition p036_fizz_buzz_safety_wit_25 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q > 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 13 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition p036_fizz_buzz_safety_wit_26 := 
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
) \/
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
).

Definition p036_fizz_buzz_safety_wit_26_split_goal_1 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ”
.

Definition p036_fizz_buzz_safety_wit_26_split_goal_2 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p036_fizz_buzz_safety_wit_27 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p036_fizz_buzz_safety_wit_28 := 
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
) \/
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
).

Definition p036_fizz_buzz_safety_wit_28_split_goal_1 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ”
.

Definition p036_fizz_buzz_safety_wit_28_split_goal_2 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p036_fizz_buzz_safety_wit_29 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p036_fizz_buzz_safety_wit_30 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((q <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_31 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p036_fizz_buzz_safety_wit_32 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((q <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_33 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p036_fizz_buzz_safety_wit_34 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) <> 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((q <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_35 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) <> 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p036_fizz_buzz_safety_wit_36 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) <> 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((q <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p036_fizz_buzz_safety_wit_37 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) <> 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p036_fizz_buzz_safety_wit_38 := 
forall (n_pre: Z) (i: Z) (count: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (count = (fizz_buzz_count_36 ((i + 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p036_fizz_buzz_entail_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH2 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (0 = (fizz_buzz_count_36 (0))) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (0 = (fizz_buzz_count_36 (0))) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (n_pre < 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (0 = (fizz_buzz_count_36 (0))) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (n_pre < 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (0 = (fizz_buzz_count_36 (0))) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_2_1 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_2_2 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 11 ) ) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (0 <= n_pre)) (PreH8 : (0 <= count)) (PreH9 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH10 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_2_3 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) = 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= n_pre)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_2_4 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) = 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits (i)) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (i)) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_3_1 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ (((count + 1 ) + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((count + 1 ) = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ (((count + 1 ) + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((count + 1 ) = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_3_2 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) = 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ (((count + 1 ) + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((count + 1 ) = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ (((count + 1 ) + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((count + 1 ) = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_3_3 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) <> 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 11 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_3_4 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : ((q % ( 10 ) ) <> 7)) (PreH2 : (q > 0)) (PreH3 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH4 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((i % ( 13 ) ) = 0)) (PreH8 : (0 <= q)) (PreH9 : (q <= i)) (PreH10 : (0 <= count)) (PreH11 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH12 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 11 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((i % ( 13 ) ) = 0) ” 
  &&  “ (0 <= (q ÷ 10 )) ” 
  &&  “ ((q ÷ 10 ) <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ ((count + (count_sevens_in_digits ((q ÷ 10 ))) ) <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits ((q ÷ 10 ))) )) ”
  &&  emp)
.

Definition p036_fizz_buzz_entail_wit_4_1 := 
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
).

Definition p036_fizz_buzz_entail_wit_4_1_split_goal_1 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
.

Definition p036_fizz_buzz_entail_wit_4_2 := 
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= n_pre)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= n_pre)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
).

Definition p036_fizz_buzz_entail_wit_4_2_split_goal_1 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : ((i % ( 13 ) ) <> 0)) (PreH2 : ((i % ( 11 ) ) <> 0)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH5 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= n_pre)) (PreH9 : (0 <= count)) (PreH10 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
.

Definition p036_fizz_buzz_entail_wit_4_3 := 
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q <= 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 13 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q <= 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 13 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
).

Definition p036_fizz_buzz_entail_wit_4_3_split_goal_1 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q <= 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 13 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
.

Definition p036_fizz_buzz_entail_wit_4_4 := 
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q <= 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 11 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q <= 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 11 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp
).

Definition p036_fizz_buzz_entail_wit_4_4_split_goal_1 := 
forall (n_pre: Z) (count: Z) (q: Z) (i: Z) (PreH1 : (q <= 0)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((i % ( 11 ) ) = 0)) (PreH7 : (0 <= q)) (PreH8 : (q <= i)) (PreH9 : (0 <= count)) (PreH10 : ((count + (count_sevens_in_digits (q)) ) <= (fizz_buzz_count_36 (n_pre)))) (PreH11 : (count = (((fizz_buzz_count_36 (i)) + (count_sevens_in_digits (i)) ) - (count_sevens_in_digits (q)) ))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
.

Definition p036_fizz_buzz_entail_wit_5 := 
forall (n_pre: Z) (i: Z) (count: Z) (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (count = (fizz_buzz_count_36 ((i + 1 ))))) ,
  TT && emp 
|--
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (n_pre < 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp)
  ||
  (“ (0 <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ ((fizz_buzz_count_36 (n_pre)) <= INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (n_pre < 0) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (fizz_buzz_count_36 (n_pre))) ” 
  &&  “ (count = (fizz_buzz_count_36 ((i + 1 )))) ”
  &&  emp)
.

Definition p036_fizz_buzz_return_wit_1 := 
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
  &&  emp
).

Definition p036_fizz_buzz_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
.

Definition p036_fizz_buzz_return_wit_2 := 
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
  &&  emp
).

Definition p036_fizz_buzz_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
.

Definition p036_fizz_buzz_return_wit_3 := 
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (n_pre < 0)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (n_pre < 0)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
  &&  emp
).

Definition p036_fizz_buzz_return_wit_3_split_goal_1 := 
forall (n_pre: Z) (count: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= (fizz_buzz_count_36 (n_pre)))) (PreH3 : ((fizz_buzz_count_36 (n_pre)) <= INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (n_pre < 0)) (PreH6 : (i = 0)) (PreH7 : (0 <= count)) (PreH8 : (count <= (fizz_buzz_count_36 (n_pre)))) (PreH9 : (count = (fizz_buzz_count_36 (i)))) ,
  TT && emp 
|--
  “ (count = (fizz_buzz_count_36 (n_pre))) ”
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p036_fizz_buzz_safety_wit_1 : p036_fizz_buzz_safety_wit_1.
Axiom proof_of_p036_fizz_buzz_safety_wit_2 : p036_fizz_buzz_safety_wit_2.
Axiom proof_of_p036_fizz_buzz_safety_wit_3 : p036_fizz_buzz_safety_wit_3.
Axiom proof_of_p036_fizz_buzz_safety_wit_4 : p036_fizz_buzz_safety_wit_4.
Axiom proof_of_p036_fizz_buzz_safety_wit_5 : p036_fizz_buzz_safety_wit_5.
Axiom proof_of_p036_fizz_buzz_safety_wit_6 : p036_fizz_buzz_safety_wit_6.
Axiom proof_of_p036_fizz_buzz_safety_wit_7 : p036_fizz_buzz_safety_wit_7.
Axiom proof_of_p036_fizz_buzz_safety_wit_8 : p036_fizz_buzz_safety_wit_8.
Axiom proof_of_p036_fizz_buzz_safety_wit_9 : p036_fizz_buzz_safety_wit_9.
Axiom proof_of_p036_fizz_buzz_safety_wit_10 : p036_fizz_buzz_safety_wit_10.
Axiom proof_of_p036_fizz_buzz_safety_wit_11 : p036_fizz_buzz_safety_wit_11.
Axiom proof_of_p036_fizz_buzz_safety_wit_12 : p036_fizz_buzz_safety_wit_12.
Axiom proof_of_p036_fizz_buzz_safety_wit_13 : p036_fizz_buzz_safety_wit_13.
Axiom proof_of_p036_fizz_buzz_safety_wit_14 : p036_fizz_buzz_safety_wit_14.
Axiom proof_of_p036_fizz_buzz_safety_wit_15 : p036_fizz_buzz_safety_wit_15.
Axiom proof_of_p036_fizz_buzz_safety_wit_16 : p036_fizz_buzz_safety_wit_16.
Axiom proof_of_p036_fizz_buzz_safety_wit_17 : p036_fizz_buzz_safety_wit_17.
Axiom proof_of_p036_fizz_buzz_safety_wit_18 : p036_fizz_buzz_safety_wit_18.
Axiom proof_of_p036_fizz_buzz_safety_wit_19 : p036_fizz_buzz_safety_wit_19.
Axiom proof_of_p036_fizz_buzz_safety_wit_20 : p036_fizz_buzz_safety_wit_20.
Axiom proof_of_p036_fizz_buzz_safety_wit_21 : p036_fizz_buzz_safety_wit_21.
Axiom proof_of_p036_fizz_buzz_safety_wit_22 : p036_fizz_buzz_safety_wit_22.
Axiom proof_of_p036_fizz_buzz_safety_wit_23 : p036_fizz_buzz_safety_wit_23.
Axiom proof_of_p036_fizz_buzz_safety_wit_24 : p036_fizz_buzz_safety_wit_24.
Axiom proof_of_p036_fizz_buzz_safety_wit_25 : p036_fizz_buzz_safety_wit_25.
Axiom proof_of_p036_fizz_buzz_safety_wit_26 : p036_fizz_buzz_safety_wit_26.
Axiom proof_of_p036_fizz_buzz_safety_wit_27 : p036_fizz_buzz_safety_wit_27.
Axiom proof_of_p036_fizz_buzz_safety_wit_28 : p036_fizz_buzz_safety_wit_28.
Axiom proof_of_p036_fizz_buzz_safety_wit_29 : p036_fizz_buzz_safety_wit_29.
Axiom proof_of_p036_fizz_buzz_safety_wit_30 : p036_fizz_buzz_safety_wit_30.
Axiom proof_of_p036_fizz_buzz_safety_wit_31 : p036_fizz_buzz_safety_wit_31.
Axiom proof_of_p036_fizz_buzz_safety_wit_32 : p036_fizz_buzz_safety_wit_32.
Axiom proof_of_p036_fizz_buzz_safety_wit_33 : p036_fizz_buzz_safety_wit_33.
Axiom proof_of_p036_fizz_buzz_safety_wit_34 : p036_fizz_buzz_safety_wit_34.
Axiom proof_of_p036_fizz_buzz_safety_wit_35 : p036_fizz_buzz_safety_wit_35.
Axiom proof_of_p036_fizz_buzz_safety_wit_36 : p036_fizz_buzz_safety_wit_36.
Axiom proof_of_p036_fizz_buzz_safety_wit_37 : p036_fizz_buzz_safety_wit_37.
Axiom proof_of_p036_fizz_buzz_safety_wit_38 : p036_fizz_buzz_safety_wit_38.
Axiom proof_of_p036_fizz_buzz_entail_wit_1 : p036_fizz_buzz_entail_wit_1.
Axiom proof_of_p036_fizz_buzz_entail_wit_2_1 : p036_fizz_buzz_entail_wit_2_1.
Axiom proof_of_p036_fizz_buzz_entail_wit_2_2 : p036_fizz_buzz_entail_wit_2_2.
Axiom proof_of_p036_fizz_buzz_entail_wit_2_3 : p036_fizz_buzz_entail_wit_2_3.
Axiom proof_of_p036_fizz_buzz_entail_wit_2_4 : p036_fizz_buzz_entail_wit_2_4.
Axiom proof_of_p036_fizz_buzz_entail_wit_3_1 : p036_fizz_buzz_entail_wit_3_1.
Axiom proof_of_p036_fizz_buzz_entail_wit_3_2 : p036_fizz_buzz_entail_wit_3_2.
Axiom proof_of_p036_fizz_buzz_entail_wit_3_3 : p036_fizz_buzz_entail_wit_3_3.
Axiom proof_of_p036_fizz_buzz_entail_wit_3_4 : p036_fizz_buzz_entail_wit_3_4.
Axiom proof_of_p036_fizz_buzz_entail_wit_4_1 : p036_fizz_buzz_entail_wit_4_1.
Axiom proof_of_p036_fizz_buzz_entail_wit_4_2 : p036_fizz_buzz_entail_wit_4_2.
Axiom proof_of_p036_fizz_buzz_entail_wit_4_3 : p036_fizz_buzz_entail_wit_4_3.
Axiom proof_of_p036_fizz_buzz_entail_wit_4_4 : p036_fizz_buzz_entail_wit_4_4.
Axiom proof_of_p036_fizz_buzz_entail_wit_5 : p036_fizz_buzz_entail_wit_5.
Axiom proof_of_p036_fizz_buzz_return_wit_1 : p036_fizz_buzz_return_wit_1.
Axiom proof_of_p036_fizz_buzz_return_wit_2 : p036_fizz_buzz_return_wit_2.
Axiom proof_of_p036_fizz_buzz_return_wit_3 : p036_fizz_buzz_return_wit_3.

End VC_Correct.
