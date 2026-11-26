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

(*----- Function p094_skjkasdkd -----*)

Definition p094_skjkasdkd_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_94_pre lv ) ” 
  &&  “ (list_nonneg_int_range lv ) ”
  &&  ((( &( "largest" ) )) # Int  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_94_pre lv ) ” 
  &&  “ (list_nonneg_int_range lv ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "largest" ) )) # Int  |-> 0)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p094_skjkasdkd_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) > 1) ” 
  &&  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  ((( &( "prime" ) )) # Int  |->_)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
  **  ((( &( "x" ) )) # Int  |-> (Znth i lv0 0))
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p094_skjkasdkd_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) > 1) ” 
  &&  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> 1)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
  **  ((( &( "x" ) )) # Int  |-> (Znth i lv0 0))
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p094_skjkasdkd_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((x <> (INT_MIN)) \/ (j <> (-1))) ” 
  &&  “ (j <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0: (@list Z)) ,
  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((x <> (INT_MIN)) \/ (j <> (-1))) ” 
  &&  “ (j <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0: (@list Z)) ,
  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0: (@list Z)) ,
  “ ((x % ( j ) ) = 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0: (@list Z)) ,
  “ ((x % ( j ) ) <> 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0: (@list Z)) ,
  “ ((x % ( j ) ) = 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ False ”
.

Definition p094_skjkasdkd_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime <> 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ False ”
.

Definition p094_skjkasdkd_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) <= 1) ” 
  &&  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) <= largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime <> 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "largest" ) )) # Int  |-> x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p094_skjkasdkd_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p094_skjkasdkd_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (largest > 0) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((sum + (largest % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (largest % ( 10 ) ) )) ”
.

Definition p094_skjkasdkd_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (largest > 0) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((largest <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (largest > 0) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p094_skjkasdkd_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (largest > 0) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (largest % ( 10 ) ) ))
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((largest <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p094_skjkasdkd_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (largest > 0) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (largest % ( 10 ) ) ))
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p094_skjkasdkd_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_94_pre lv ) ” 
  &&  “ (list_nonneg_int_range lv ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix 0 lv0 0 ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) > 1) ” 
  &&  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  EX (lv0_2: (@list Z)) ,
  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ” 
  &&  “ ((Znth i lv0 0) = (Znth (i) (lv0_2) (0))) ” 
  &&  “ (prime_scan_state (Znth i lv0 0) 2 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
.

Definition p094_skjkasdkd_entail_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0_2: (@list Z)) ,
  “ (j > (x ÷ j )) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ” 
  &&  “ (x = (Znth (i) (lv0_2) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  (EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 ))
  ||
  (EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 ))
.

Definition p094_skjkasdkd_entail_wit_4_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0_2: (@list Z)) ,
  “ ((x % ( j ) ) = 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ” 
  &&  “ (x = (Znth (i) (lv0_2) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x (j + 1 ) 0 ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_4_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (j: Z) (prime: Z) (x: Z) (i: Z) (largest: Z) (lv0_2: (@list Z)) ,
  “ ((x % ( j ) ) <> 0) ” 
  &&  “ (j <= (x ÷ j )) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ” 
  &&  “ (x = (Znth (i) (lv0_2) (0))) ” 
  &&  “ (prime_scan_state x j prime ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (prime_scan_state x (j + 1 ) prime ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_5_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_5_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_6_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime <> 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime <> 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_6_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime <> 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ” 
  &&  “ (x = (Znth (i) (lv0) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime <> 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_7_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0_2: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ” 
  &&  “ (x = (Znth (i) (lv0_2) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 1) ” 
  &&  “ (prime <> 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix (i + 1 ) lv0 x ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_7_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0_2: (@list Z)) (largest: Z) (i: Z) (x: Z) (prime: Z) (j: Z) ,
  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ” 
  &&  “ (x = (Znth (i) (lv0_2) (0))) ” 
  &&  “ (x > 1) ” 
  &&  “ (prime_scan_state x j prime ) ” 
  &&  “ (prime = 0) ” 
  &&  “ (prime = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix (i + 1 ) lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_7_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0_2: (@list Z)) ,
  “ ((Znth i lv0_2 0) <= largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix (i + 1 ) lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_7_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0_2: (@list Z)) ,
  “ ((Znth i lv0_2 0) <= 1) ” 
  &&  “ ((Znth i lv0_2 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix (i + 1 ) lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0_2: (@list Z)) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0_2 largest ) ”
  &&  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 largest ) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (largest <= INT_MAX) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (lv0_2: (@list Z)) (largest: Z) ,
  “ (lv = lv0_2) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0_2 largest ) ” 
  &&  “ (0 <= largest) ” 
  &&  “ (largest <= INT_MAX) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (sum: Z)  (original: Z)  (i: Z)  (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_entail_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original_2: Z) (i: Z) (lv0_2: (@list Z)) ,
  “ (largest > 0) ” 
  &&  “ (lv = lv0_2) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0_2 original_2 ) ” 
  &&  “ (digit_sum_state original_2 largest sum ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0_2 )
|--
  EX (original: Z)  (lv0: (@list Z)) ,
  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original (largest ÷ 10 ) (sum + (largest % ( 10 ) ) ) ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
.

Definition p094_skjkasdkd_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (sum: Z) (original: Z) (i: Z) (lv0: (@list Z)) ,
  “ (largest <= 0) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (largest_prime_prefix lst_size_pre lv0 original ) ” 
  &&  “ (digit_sum_state original largest sum ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (problem_94_spec lv sum ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p094_skjkasdkd_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv0 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv0 )
.

Definition p094_skjkasdkd_partial_solve_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv0 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv0 )
.

Definition p094_skjkasdkd_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (largest: Z) (i: Z) (lv0: (@list Z)) ,
  “ ((Znth i lv0 0) > 1) ” 
  &&  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv0 )
|--
  “ ((Znth i lv0 0) > 1) ” 
  &&  “ ((Znth i lv0 0) > largest) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = lv0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (largest_prime_prefix i lv0 largest ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv0 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv0 )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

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
Axiom proof_of_p094_skjkasdkd_safety_wit_23 : p094_skjkasdkd_safety_wit_23.
Axiom proof_of_p094_skjkasdkd_safety_wit_24 : p094_skjkasdkd_safety_wit_24.
Axiom proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_3 : p094_skjkasdkd_entail_wit_3.
Axiom proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_5_1 : p094_skjkasdkd_entail_wit_5_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_5_2 : p094_skjkasdkd_entail_wit_5_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_6_1 : p094_skjkasdkd_entail_wit_6_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_6_2 : p094_skjkasdkd_entail_wit_6_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_7_1 : p094_skjkasdkd_entail_wit_7_1.
Axiom proof_of_p094_skjkasdkd_entail_wit_7_2 : p094_skjkasdkd_entail_wit_7_2.
Axiom proof_of_p094_skjkasdkd_entail_wit_7_3 : p094_skjkasdkd_entail_wit_7_3.
Axiom proof_of_p094_skjkasdkd_entail_wit_7_4 : p094_skjkasdkd_entail_wit_7_4.
Axiom proof_of_p094_skjkasdkd_entail_wit_8 : p094_skjkasdkd_entail_wit_8.
Axiom proof_of_p094_skjkasdkd_entail_wit_9 : p094_skjkasdkd_entail_wit_9.
Axiom proof_of_p094_skjkasdkd_entail_wit_10 : p094_skjkasdkd_entail_wit_10.
Axiom proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Axiom proof_of_p094_skjkasdkd_partial_solve_wit_1 : p094_skjkasdkd_partial_solve_wit_1.
Axiom proof_of_p094_skjkasdkd_partial_solve_wit_2 : p094_skjkasdkd_partial_solve_wit_2.
Axiom proof_of_p094_skjkasdkd_partial_solve_wit_3 : p094_skjkasdkd_partial_solve_wit_3.

End VC_Correct.
