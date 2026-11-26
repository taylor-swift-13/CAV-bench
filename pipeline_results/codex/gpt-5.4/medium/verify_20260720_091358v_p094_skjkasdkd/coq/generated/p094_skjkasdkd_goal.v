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
Require Import p094_skjkasdkd.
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

(*----- Function p094_skjkasdkd -----*)

Definition p094_skjkasdkd_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "largest" ) )) # Int  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "largest" ) )) # Int  |-> 0)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p094_skjkasdkd_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) > 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  ((( &( "prime" ) )) # Int  |->_)
  **  (IntArray.full lst_pre lst_size_pre l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p094_skjkasdkd_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) > 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> 1)
  **  (IntArray.full lst_pre lst_size_pre l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p094_skjkasdkd_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((x <> (INT_MIN)) \/ (j <> (-1))) ” 
  &&  “ (j <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((x <> (INT_MIN)) \/ (j <> (-1))) ” 
  &&  “ (j <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ ((x % ( j ) ) = 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ ((x % ( j ) ) <> 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ ((x % ( j ) ) = 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prime" ) )) # Int  |-> 0)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) <= 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) <= largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (j > (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ” 
  &&  “ (prime = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (j > (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ” 
  &&  “ (prime <> 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> x)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest > 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (largest % ( 10 ) ) )) ”
.

Definition p094_skjkasdkd_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest > 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((largest <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest > 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p094_skjkasdkd_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest > 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (largest % ( 10 ) ) ))
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((largest <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest > 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (largest % ( 10 ) ) ))
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p094_skjkasdkd_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue 0 (sublist (0) (0) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) (d_2: Z) ,
  “ ((Znth i l 0) > 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ ((Znth i l 0) = (Znth (i) (l) (0))) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ ((Znth i l 0) > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= (((Znth i l 0) ÷ 2 ) + 1 )) ” 
  &&  “ ((1 = 1) -> forall (d: Z) , (((2 <= d) /\ (d < 2)) -> (((Znth i l 0) % ( d ) ) <> 0))) ” 
  &&  “ ((1 = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < 2)) /\ (((Znth i l 0) % ( d_2 ) ) = 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_3_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ ((x % ( j ) ) = 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= ((x ÷ (j + 1 ) ) + 1 )) ” 
  &&  “ ((0 = 1) -> forall (d: Z) , (((2 <= d) /\ (d < (j + 1 ))) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((0 = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < (j + 1 ))) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_3_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ ((x % ( j ) ) <> 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= ((x ÷ (j + 1 ) ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < (j + 1 ))) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < (j + 1 ))) /\ ((x % ( d_2 ) ) = 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_4_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (j > (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ” 
  &&  “ (prime <> 0) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue x (sublist (0) ((i + 1 )) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_4_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (d_2: Z) (prime: Z) (j: Z) (largest: Z) (x: Z) (i: Z) ,
  “ (j > (x ÷ j )) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (x = (Znth (i) (l) (0))) ” 
  &&  “ (x > largest) ” 
  &&  “ (x > 1) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= ((x ÷ j ) + 1 )) ” 
  &&  “ ((prime = 1) -> forall (d: Z) , (((2 <= d) /\ (d < j)) -> ((x % ( d ) ) <> 0))) ” 
  &&  “ ((prime = 0) -> exists (d_2: Z) , (((2 <= d_2) /\ (d_2 < j)) /\ ((x % ( d_2 ) ) = 0))) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) ((i + 1 )) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_4_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) <= largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) ((i + 1 )) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_4_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) <= 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) ((i + 1 )) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  EX (p: Z) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (0 + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ ((0 + (digit_sum (largest)) ) = (digit_sum (p))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_entail_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p_2: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest > 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p_2 l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p_2))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  EX (p: Z) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= (largest ÷ 10 )) ” 
  &&  “ (0 <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (((sum + (largest % ( 10 ) ) ) + ((largest ÷ 10 ) % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((sum + (largest % ( 10 ) ) ) + ((largest ÷ 10 ) % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p l ) ” 
  &&  “ (((sum + (largest % ( 10 ) ) ) + (digit_sum ((largest ÷ 10 ))) ) = (digit_sum (p))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (p_2: Z) (sum: Z) (largest: Z) (i: Z) ,
  “ (largest <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (0 <= sum) ” 
  &&  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= (sum + (largest % ( 10 ) ) )) ” 
  &&  “ (LargestPrimeValue p_2 l ) ” 
  &&  “ ((sum + (digit_sum (largest)) ) = (digit_sum (p_2))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  EX (p: Z) ,
  “ (LargestPrimeValue p l ) ” 
  &&  “ (sum = (digit_sum (p))) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p094_skjkasdkd_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre l )
.

Definition p094_skjkasdkd_partial_solve_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre l )
.

Definition p094_skjkasdkd_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (largest: Z) (i: Z) ,
  “ ((Znth i l 0) > 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ ((Znth i l 0) > 1) ” 
  &&  “ ((Znth i l 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestPrimeValue largest (sublist (0) (i) (l)) ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p094_skjkasdkd_safety_wit_1 : p094_skjkasdkd_safety_wit_1.
Axiom proof_of_p094_skjkasdkd_safety_wit_2 : p094_skjkasdkd_safety_wit_2.
Axiom proof_of_p094_skjkasdkd_safety_wit_3 : p094_skjkasdkd_safety_wit_3.
Axiom proof_of_p094_skjkasdkd_safety_wit_4 : p094_skjkasdkd_safety_wit_4.
Axiom proof_of_p094_skjkasdkd_safety_wit_5 : p094_skjkasdkd_safety_wit_5.
Axiom proof_of_p094_skjkasdkd_safety_wit_6 : p094_skjkasdkd_safety_wit_6.
Axiom proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Axiom proof_of_p094_skjkasdkd_safety_wit_8 : p094_skjkasdkd_safety_wit_8.
Axiom proof_of_p094_skjkasdkd_safety_wit_9 : p094_skjkasdkd_safety_wit_9.
Axiom proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Axiom proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Axiom proof_of_p094_skjkasdkd_safety_wit_12 : p094_skjkasdkd_safety_wit_12.
Axiom proof_of_p094_skjkasdkd_safety_wit_13 : p094_skjkasdkd_safety_wit_13.
Axiom proof_of_p094_skjkasdkd_safety_wit_14 : p094_skjkasdkd_safety_wit_14.
Axiom proof_of_p094_skjkasdkd_safety_wit_15 : p094_skjkasdkd_safety_wit_15.
Axiom proof_of_p094_skjkasdkd_safety_wit_16 : p094_skjkasdkd_safety_wit_16.
Axiom proof_of_p094_skjkasdkd_safety_wit_17 : p094_skjkasdkd_safety_wit_17.
Axiom proof_of_p094_skjkasdkd_safety_wit_18 : p094_skjkasdkd_safety_wit_18.
Axiom proof_of_p094_skjkasdkd_safety_wit_19 : p094_skjkasdkd_safety_wit_19.
Axiom proof_of_p094_skjkasdkd_safety_wit_20 : p094_skjkasdkd_safety_wit_20.
Axiom proof_of_p094_skjkasdkd_safety_wit_21 : p094_skjkasdkd_safety_wit_21.
Axiom proof_of_p094_skjkasdkd_safety_wit_22 : p094_skjkasdkd_safety_wit_22.
Axiom proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_3_1 : p094_skjkasdkd_entail_wit_3_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_3_2 : p094_skjkasdkd_entail_wit_3_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_4_3 : p094_skjkasdkd_entail_wit_4_3.
Axiom proof_of_p094_skjkasdkd_entail_wit_4_4 : p094_skjkasdkd_entail_wit_4_4.
Axiom proof_of_p094_skjkasdkd_entail_wit_5 : p094_skjkasdkd_entail_wit_5.
Axiom proof_of_p094_skjkasdkd_entail_wit_6 : p094_skjkasdkd_entail_wit_6.
Axiom proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Axiom proof_of_p094_skjkasdkd_partial_solve_wit_1 : p094_skjkasdkd_partial_solve_wit_1.
Axiom proof_of_p094_skjkasdkd_partial_solve_wit_2 : p094_skjkasdkd_partial_solve_wit_2.
Axiom proof_of_p094_skjkasdkd_partial_solve_wit_3 : p094_skjkasdkd_partial_solve_wit_3.

End VC_Correct.
