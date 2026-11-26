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
Require Import string_bridge.
Require Import p143_words_in_sentence.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function is_prime_len -----*)

Definition is_prime_len_safety_wit_1 := 
forall (len_pre: Z) ,
  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ”
  &&  ((( &( "composite" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_len_safety_wit_2 := 
forall (len_pre: Z) ,
  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ”
  &&  ((( &( "composite" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition is_prime_len_safety_wit_3 := 
forall (len_pre: Z) ,
  “ (len_pre < 2) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ”
  &&  ((( &( "composite" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_len_safety_wit_4 := 
forall (len_pre: Z) ,
  “ (len_pre >= 2) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ”
  &&  ((( &( "composite" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition is_prime_len_safety_wit_5 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ ((len_pre <> (INT_MIN)) \/ (j <> (-1))) ” 
  &&  “ (j <> 0) ”
.

Definition is_prime_len_safety_wit_6 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ ((len_pre <> (INT_MIN)) \/ (j <> (-1))) ” 
  &&  “ (j <> 0) ”
.

Definition is_prime_len_safety_wit_7 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_len_safety_wit_8 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_len_safety_wit_9 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) = 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_len_safety_wit_10 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) = 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_len_safety_wit_11 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) <> 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition is_prime_len_safety_wit_12 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) <> 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition is_prime_len_safety_wit_13 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) = 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> 1)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition is_prime_len_safety_wit_14 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) = 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> 1)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition is_prime_len_safety_wit_15 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_len_safety_wit_16 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_len_safety_wit_17 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (composite = 1) ” 
  &&  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ False ”
.

Definition is_prime_len_safety_wit_18 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (composite <> 1) ” 
  &&  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ False ”
.

Definition is_prime_len_safety_wit_19 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (composite = 1) ” 
  &&  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_len_safety_wit_20 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (composite <> 1) ” 
  &&  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len_pre)
  **  ((( &( "composite" ) )) # Int  |-> composite)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_len_entail_wit_1 := 
forall (len_pre: Z) ,
  “ (len_pre >= 2) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ”
  &&  emp
|--
  (“ (2 <= 2) ” 
  &&  “ (2 <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (0 = 1) ” 
  &&  “ (prime_loop_state len_pre 2 0 ) ”
  &&  emp)
  ||
  (“ (2 <= 2) ” 
  &&  “ (2 <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (0 = 0) ” 
  &&  “ (prime_loop_state len_pre 2 0 ) ”
  &&  emp)
.

Definition is_prime_len_entail_wit_2_1 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) = 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  emp
|--
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (1 = 1) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) 1 ) ”
  &&  emp)
  ||
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (1 = 0) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) 1 ) ”
  &&  emp)
.

Definition is_prime_len_entail_wit_2_2 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) = 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  emp
|--
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (1 = 1) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) 1 ) ”
  &&  emp)
  ||
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (1 = 0) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) 1 ) ”
  &&  emp)
.

Definition is_prime_len_entail_wit_2_3 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) <> 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  emp
|--
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) composite ) ”
  &&  emp)
  ||
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) composite ) ”
  &&  emp)
.

Definition is_prime_len_entail_wit_2_4 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ ((len_pre % ( j ) ) <> 0) ” 
  &&  “ (j < len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  emp
|--
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) composite ) ”
  &&  emp)
  ||
  (“ (2 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre (j + 1 ) composite ) ”
  &&  emp)
.

Definition is_prime_len_return_wit_1 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (composite <> 1) ” 
  &&  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 0) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  emp
|--
  “ (1 = (prime_len_flag (len_pre))) ”
  &&  emp
.

Definition is_prime_len_return_wit_2 := 
forall (len_pre: Z) (composite: Z) (j: Z) ,
  “ (composite = 1) ” 
  &&  “ (j >= len_pre) ” 
  &&  “ (2 <= j) ” 
  &&  “ (j <= len_pre) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ” 
  &&  “ (composite = 1) ” 
  &&  “ (prime_loop_state len_pre j composite ) ”
  &&  emp
|--
  “ (0 = (prime_len_flag (len_pre))) ”
  &&  emp
.

Definition is_prime_len_return_wit_3 := 
forall (len_pre: Z) ,
  “ (len_pre < 2) ” 
  &&  “ (0 <= len_pre) ” 
  &&  “ (len_pre <= 100) ”
  &&  emp
|--
  “ (0 = (prime_len_flag (len_pre))) ”
  &&  emp
.

(*----- Function p143_words_in_sentence -----*)

Definition p143_words_in_sentence_safety_wit_1 := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence_pre)
|--
  “ ((retval + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 2 )) ”
.

Definition p143_words_in_sentence_safety_wit_2 := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p143_words_in_sentence_safety_wit_3 := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 2 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_4 := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 2 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p143_words_in_sentence_safety_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p143_words_in_sentence_safety_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ False ”
.

Definition p143_words_in_sentence_safety_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ False ”
.

Definition p143_words_in_sentence_safety_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p143_words_in_sentence_safety_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p143_words_in_sentence_safety_wit_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_13 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "word_len" ) )) # Int  |->_)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition p143_words_in_sentence_safety_wit_14 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "word_len" ) )) # Int  |->_)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition p143_words_in_sentence_safety_wit_15 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_16 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_17 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_18 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_19 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p143_words_in_sentence_safety_wit_20 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p143_words_in_sentence_safety_wit_21 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition p143_words_in_sentence_safety_wit_22 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_23 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition p143_words_in_sentence_safety_wit_24 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_25 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len <= 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_26 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len <= 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_27 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 1 ))
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_28 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "prime" ) )) # Int  |-> retval)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 1 ))
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_safety_wit_29 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "word_len" ) )) # Int  |-> word_len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition p143_words_in_sentence_safety_wit_30 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons ((Znth (start + k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "word_len" ) )) # Int  |-> word_len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition p143_words_in_sentence_safety_wit_31 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons ((Znth (start + k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "word_len" ) )) # Int  |-> word_len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p143_words_in_sentence_safety_wit_32 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons ((Znth (start + k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "word_len" ) )) # Int  |-> word_len)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 1 ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p143_words_in_sentence_safety_wit_33 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p143_words_in_sentence_entail_wit_1 := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 2 ) )
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 < (len + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < (len + 2 )) ” 
  &&  “ (0 = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (0) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (((i + 1 ) < len) -> ((Znth ((i + 1 )) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len (i + 1 ) ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l i ) ” 
  &&  “ (word_chars l i i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= start) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (i + 1 ) ) ” 
  &&  “ (((i + 1 ) < len) -> ((Znth ((i + 1 )) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_6_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l_2) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= (out_len + 1 )) ” 
  &&  “ ((out_len + 1 ) < (len + 2 )) ” 
  &&  “ ((out_len + 1 ) = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (0) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + (i - start ) ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (i - start ) ) < (len + 1 )) ” 
  &&  “ (retval = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) out_l )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_6_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l_2) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= (out_len + 1 )) ” 
  &&  “ ((out_len + 1 ) < (len + 2 )) ” 
  &&  “ ((out_len + 1 ) = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (0) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + (i - start ) ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (i - start ) ) < (len + 1 )) ” 
  &&  “ (retval = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) out_l )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_6_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len <= 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (0) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + (i - start ) ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (i - start ) ) < (len + 1 )) ” 
  &&  “ (retval = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_6_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len <= 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (0) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + (i - start ) ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (i - start ) ) < (len + 1 )) ” 
  &&  “ (retval = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l_2: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full out (out_len + 1 ) (app (out_l_2) ((cons ((Znth (start + k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= word_len) ” 
  &&  “ (0 <= (out_len + 1 )) ” 
  &&  “ ((out_len + 1 ) < (len + 2 )) ” 
  &&  “ ((out_len + 1 ) = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) ((k + 1 )) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) out_l )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_8_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_8_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_8_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_entail_wit_8_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l_2: (@list Z)) (out_len: Z) (word_len: Z) (k_2: Z) ,
  “ (k_2 >= word_len) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (word_copy_prefix (start) (k_2) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  EX (out_l: (@list Z))  (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_return_wit_1 := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l_2: (@list Z)) (out_len_2: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len_2) ” 
  &&  “ (out_len_2 < (len + 2 )) ” 
  &&  “ (out_len_2 = (Zlength (out_l_2))) ” 
  &&  “ (out_l_2 = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full out (out_len_2 + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (out_len_2 + 1 ) (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ (0 <= out_len) ” 
  &&  “ (out_len <= (len + 1 )) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (out_l = (words_in_sentence_output (l))) ” 
  &&  “ (problem_143_spec l out_l ) ”
  &&  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 2 ) )
.

Definition p143_words_in_sentence_partial_solve_wit_1_pure := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence_pre)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p143_words_in_sentence_partial_solve_wit_1_aux := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p143_words_in_sentence_partial_solve_wit_1 := p143_words_in_sentence_partial_solve_wit_1_pure -> p143_words_in_sentence_partial_solve_wit_1_aux.

Definition p143_words_in_sentence_partial_solve_wit_2_pure := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence_pre)
|--
  “ ((retval + 2 ) > 0) ”
.

Definition p143_words_in_sentence_partial_solve_wit_2_aux := 
forall (sentence_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((retval + 2 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full sentence_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p143_words_in_sentence_partial_solve_wit_2 := p143_words_in_sentence_partial_solve_wit_2_pure -> p143_words_in_sentence_partial_solve_wit_2_aux.

Definition p143_words_in_sentence_partial_solve_wit_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) = 32)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (((sentence + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i sentence i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_partial_solve_wit_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (((sentence + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i sentence i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_partial_solve_wit_5_pure := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "prime" ) )) # Int  |->_)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) <= 100) ”
.

Definition p143_words_in_sentence_partial_solve_wit_5_aux := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) <= 100) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_partial_solve_wit_5 := p143_words_in_sentence_partial_solve_wit_5_pure -> p143_words_in_sentence_partial_solve_wit_5_aux.

Definition p143_words_in_sentence_partial_solve_wit_6_pure := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  ((( &( "prime" ) )) # Int  |->_)
  **  ((( &( "word_len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "sentence" ) )) # Ptr  |-> sentence)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) <= 100) ”
.

Definition p143_words_in_sentence_partial_solve_wit_6_aux := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= (i - start )) ” 
  &&  “ ((i - start ) <= 100) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_partial_solve_wit_6 := p143_words_in_sentence_partial_solve_wit_6_pure -> p143_words_in_sentence_partial_solve_wit_6_aux.

Definition p143_words_in_sentence_partial_solve_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len out_len (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
.

Definition p143_words_in_sentence_partial_solve_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) (start: Z) (retval: Z) ,
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (out_len > 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = (prime_len_flag ((i - start )))) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (start) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start i ) ” 
  &&  “ ((i < len) -> ((Znth (i) ((app (l) ((cons (0) (nil))))) (0)) <> 32)) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len out_len (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
.

Definition p143_words_in_sentence_partial_solve_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (((sentence + ((start + k ) * sizeof(CHAR) ) )) # Char  |-> (Znth (start + k ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i sentence (start + k ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
.

Definition p143_words_in_sentence_partial_solve_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (prime: Z) (start: Z) (out_l: (@list Z)) (out_len: Z) (word_len: Z) (k: Z) ,
  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (k < word_len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= word_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (word_copy_prefix (start) (k) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k2: Z) , (((0 <= k2) /\ (k2 < len)) -> ((Znth (k2) (l) (0)) <> 0)) ” 
  &&  “ (word_start l start ) ” 
  &&  “ (word_chars l start (start + word_len ) ) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + word_len ) < (len + 1 )) ” 
  &&  “ (prime = 1) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len out_len (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
.

Definition p143_words_in_sentence_partial_solve_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (sentence: Z) (out_l: (@list Z)) (out_len: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len (len + 2 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (len + 1 )) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < (len + 2 )) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ (out_l = (words_in_sentence_prefix (i) (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len <= 100) ” 
  &&  “ (problem_143_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (scan_ready l len i ) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len out_len (len + 2 ) )
  **  (CharArray.full sentence (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_is_prime_len_safety_wit_1 : is_prime_len_safety_wit_1.
Axiom proof_of_is_prime_len_safety_wit_2 : is_prime_len_safety_wit_2.
Axiom proof_of_is_prime_len_safety_wit_3 : is_prime_len_safety_wit_3.
Axiom proof_of_is_prime_len_safety_wit_4 : is_prime_len_safety_wit_4.
Axiom proof_of_is_prime_len_safety_wit_5 : is_prime_len_safety_wit_5.
Axiom proof_of_is_prime_len_safety_wit_6 : is_prime_len_safety_wit_6.
Axiom proof_of_is_prime_len_safety_wit_7 : is_prime_len_safety_wit_7.
Axiom proof_of_is_prime_len_safety_wit_8 : is_prime_len_safety_wit_8.
Axiom proof_of_is_prime_len_safety_wit_9 : is_prime_len_safety_wit_9.
Axiom proof_of_is_prime_len_safety_wit_10 : is_prime_len_safety_wit_10.
Axiom proof_of_is_prime_len_safety_wit_11 : is_prime_len_safety_wit_11.
Axiom proof_of_is_prime_len_safety_wit_12 : is_prime_len_safety_wit_12.
Axiom proof_of_is_prime_len_safety_wit_13 : is_prime_len_safety_wit_13.
Axiom proof_of_is_prime_len_safety_wit_14 : is_prime_len_safety_wit_14.
Axiom proof_of_is_prime_len_safety_wit_15 : is_prime_len_safety_wit_15.
Axiom proof_of_is_prime_len_safety_wit_16 : is_prime_len_safety_wit_16.
Axiom proof_of_is_prime_len_safety_wit_17 : is_prime_len_safety_wit_17.
Axiom proof_of_is_prime_len_safety_wit_18 : is_prime_len_safety_wit_18.
Axiom proof_of_is_prime_len_safety_wit_19 : is_prime_len_safety_wit_19.
Axiom proof_of_is_prime_len_safety_wit_20 : is_prime_len_safety_wit_20.
Axiom proof_of_is_prime_len_entail_wit_1 : is_prime_len_entail_wit_1.
Axiom proof_of_is_prime_len_entail_wit_2_1 : is_prime_len_entail_wit_2_1.
Axiom proof_of_is_prime_len_entail_wit_2_2 : is_prime_len_entail_wit_2_2.
Axiom proof_of_is_prime_len_entail_wit_2_3 : is_prime_len_entail_wit_2_3.
Axiom proof_of_is_prime_len_entail_wit_2_4 : is_prime_len_entail_wit_2_4.
Axiom proof_of_is_prime_len_return_wit_1 : is_prime_len_return_wit_1.
Axiom proof_of_is_prime_len_return_wit_2 : is_prime_len_return_wit_2.
Axiom proof_of_is_prime_len_return_wit_3 : is_prime_len_return_wit_3.
Axiom proof_of_p143_words_in_sentence_safety_wit_1 : p143_words_in_sentence_safety_wit_1.
Axiom proof_of_p143_words_in_sentence_safety_wit_2 : p143_words_in_sentence_safety_wit_2.
Axiom proof_of_p143_words_in_sentence_safety_wit_3 : p143_words_in_sentence_safety_wit_3.
Axiom proof_of_p143_words_in_sentence_safety_wit_4 : p143_words_in_sentence_safety_wit_4.
Axiom proof_of_p143_words_in_sentence_safety_wit_5 : p143_words_in_sentence_safety_wit_5.
Axiom proof_of_p143_words_in_sentence_safety_wit_6 : p143_words_in_sentence_safety_wit_6.
Axiom proof_of_p143_words_in_sentence_safety_wit_7 : p143_words_in_sentence_safety_wit_7.
Axiom proof_of_p143_words_in_sentence_safety_wit_8 : p143_words_in_sentence_safety_wit_8.
Axiom proof_of_p143_words_in_sentence_safety_wit_9 : p143_words_in_sentence_safety_wit_9.
Axiom proof_of_p143_words_in_sentence_safety_wit_10 : p143_words_in_sentence_safety_wit_10.
Axiom proof_of_p143_words_in_sentence_safety_wit_11 : p143_words_in_sentence_safety_wit_11.
Axiom proof_of_p143_words_in_sentence_safety_wit_12 : p143_words_in_sentence_safety_wit_12.
Axiom proof_of_p143_words_in_sentence_safety_wit_13 : p143_words_in_sentence_safety_wit_13.
Axiom proof_of_p143_words_in_sentence_safety_wit_14 : p143_words_in_sentence_safety_wit_14.
Axiom proof_of_p143_words_in_sentence_safety_wit_15 : p143_words_in_sentence_safety_wit_15.
Axiom proof_of_p143_words_in_sentence_safety_wit_16 : p143_words_in_sentence_safety_wit_16.
Axiom proof_of_p143_words_in_sentence_safety_wit_17 : p143_words_in_sentence_safety_wit_17.
Axiom proof_of_p143_words_in_sentence_safety_wit_18 : p143_words_in_sentence_safety_wit_18.
Axiom proof_of_p143_words_in_sentence_safety_wit_19 : p143_words_in_sentence_safety_wit_19.
Axiom proof_of_p143_words_in_sentence_safety_wit_20 : p143_words_in_sentence_safety_wit_20.
Axiom proof_of_p143_words_in_sentence_safety_wit_21 : p143_words_in_sentence_safety_wit_21.
Axiom proof_of_p143_words_in_sentence_safety_wit_22 : p143_words_in_sentence_safety_wit_22.
Axiom proof_of_p143_words_in_sentence_safety_wit_23 : p143_words_in_sentence_safety_wit_23.
Axiom proof_of_p143_words_in_sentence_safety_wit_24 : p143_words_in_sentence_safety_wit_24.
Axiom proof_of_p143_words_in_sentence_safety_wit_25 : p143_words_in_sentence_safety_wit_25.
Axiom proof_of_p143_words_in_sentence_safety_wit_26 : p143_words_in_sentence_safety_wit_26.
Axiom proof_of_p143_words_in_sentence_safety_wit_27 : p143_words_in_sentence_safety_wit_27.
Axiom proof_of_p143_words_in_sentence_safety_wit_28 : p143_words_in_sentence_safety_wit_28.
Axiom proof_of_p143_words_in_sentence_safety_wit_29 : p143_words_in_sentence_safety_wit_29.
Axiom proof_of_p143_words_in_sentence_safety_wit_30 : p143_words_in_sentence_safety_wit_30.
Axiom proof_of_p143_words_in_sentence_safety_wit_31 : p143_words_in_sentence_safety_wit_31.
Axiom proof_of_p143_words_in_sentence_safety_wit_32 : p143_words_in_sentence_safety_wit_32.
Axiom proof_of_p143_words_in_sentence_safety_wit_33 : p143_words_in_sentence_safety_wit_33.
Axiom proof_of_p143_words_in_sentence_entail_wit_1 : p143_words_in_sentence_entail_wit_1.
Axiom proof_of_p143_words_in_sentence_entail_wit_2 : p143_words_in_sentence_entail_wit_2.
Axiom proof_of_p143_words_in_sentence_entail_wit_3 : p143_words_in_sentence_entail_wit_3.
Axiom proof_of_p143_words_in_sentence_entail_wit_4 : p143_words_in_sentence_entail_wit_4.
Axiom proof_of_p143_words_in_sentence_entail_wit_5 : p143_words_in_sentence_entail_wit_5.
Axiom proof_of_p143_words_in_sentence_entail_wit_6_1 : p143_words_in_sentence_entail_wit_6_1.
Axiom proof_of_p143_words_in_sentence_entail_wit_6_2 : p143_words_in_sentence_entail_wit_6_2.
Axiom proof_of_p143_words_in_sentence_entail_wit_6_3 : p143_words_in_sentence_entail_wit_6_3.
Axiom proof_of_p143_words_in_sentence_entail_wit_6_4 : p143_words_in_sentence_entail_wit_6_4.
Axiom proof_of_p143_words_in_sentence_entail_wit_7 : p143_words_in_sentence_entail_wit_7.
Axiom proof_of_p143_words_in_sentence_entail_wit_8_1 : p143_words_in_sentence_entail_wit_8_1.
Axiom proof_of_p143_words_in_sentence_entail_wit_8_2 : p143_words_in_sentence_entail_wit_8_2.
Axiom proof_of_p143_words_in_sentence_entail_wit_8_3 : p143_words_in_sentence_entail_wit_8_3.
Axiom proof_of_p143_words_in_sentence_entail_wit_8_4 : p143_words_in_sentence_entail_wit_8_4.
Axiom proof_of_p143_words_in_sentence_return_wit_1 : p143_words_in_sentence_return_wit_1.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_1_pure : p143_words_in_sentence_partial_solve_wit_1_pure.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_1 : p143_words_in_sentence_partial_solve_wit_1.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_2_pure : p143_words_in_sentence_partial_solve_wit_2_pure.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_2 : p143_words_in_sentence_partial_solve_wit_2.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_3 : p143_words_in_sentence_partial_solve_wit_3.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_4 : p143_words_in_sentence_partial_solve_wit_4.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_5_pure : p143_words_in_sentence_partial_solve_wit_5_pure.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_5 : p143_words_in_sentence_partial_solve_wit_5.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_6_pure : p143_words_in_sentence_partial_solve_wit_6_pure.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_6 : p143_words_in_sentence_partial_solve_wit_6.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_7 : p143_words_in_sentence_partial_solve_wit_7.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_8 : p143_words_in_sentence_partial_solve_wit_8.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_9 : p143_words_in_sentence_partial_solve_wit_9.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_10 : p143_words_in_sentence_partial_solve_wit_10.
Axiom proof_of_p143_words_in_sentence_partial_solve_wit_11 : p143_words_in_sentence_partial_solve_wit_11.

End VC_Correct.
