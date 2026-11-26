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
Require Import p155_even_odd_count.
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

(*----- Function p155_even_odd_count -----*)

Definition p155_even_odd_count_safety_wit_1 := 
forall (num_pre: Z) (retval: Z) ,
  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_2 := 
forall (num_pre: Z) (retval: Z) ,
  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_3 := 
forall (num_pre: Z) (retval: Z) ,
  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_4 := 
forall (num_pre: Z) (retval: Z) ,
  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_5 := 
forall (num_pre: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_6 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_7 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_8 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ False ”
.

Definition p155_even_odd_count_safety_wit_9 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ False ”
.

Definition p155_even_odd_count_safety_wit_10 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ ((w <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_11 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p155_even_odd_count_safety_wit_12 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (((w % ( 10 ) ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_13 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p155_even_odd_count_safety_wit_14 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_15 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) = 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition p155_even_odd_count_safety_wit_16 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) = 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_17 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) <> 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ ((n2 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n2 + 1 )) ”
.

Definition p155_even_odd_count_safety_wit_18 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) <> 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_safety_wit_19 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) <> 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> (n2 + 1 ))
|--
  “ ((w <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_20 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) <> 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> (n2 + 1 ))
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p155_even_odd_count_safety_wit_21 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) = 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> (n1 + 1 ))
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ ((w <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p155_even_odd_count_safety_wit_22 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) = 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> (w % ( 10 ) ))
  **  ((( &( "n1" ) )) # Int  |-> (n1 + 1 ))
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p155_even_odd_count_safety_wit_23 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p155_even_odd_count_safety_wit_24 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p155_even_odd_count_safety_wit_25 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p155_even_odd_count_safety_wit_26 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> n2)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p155_even_odd_count_entail_wit_1_1 := 
forall (num_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  emp
|--
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 9) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (retval = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (0) ((cons (0) (nil))))) ”
  &&  emp)
  ||
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 9) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (0 < retval) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((0 + (Znth (0) ((digits_count_by_parity (retval))) (0)) )) ((cons ((0 + (Znth (1) ((digits_count_by_parity (retval))) (0)) )) (nil))))) ”
  &&  emp)
.

Definition p155_even_odd_count_entail_wit_1_2 := 
forall (num_pre: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (he_abs_spec num_pre retval ) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  emp
|--
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 9) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 10) ” 
  &&  “ (retval = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (1) ((cons (0) (nil))))) ”
  &&  emp)
  ||
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 9) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 10) ” 
  &&  “ (0 < retval) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((1 + (Znth (0) ((digits_count_by_parity (retval))) (0)) )) ((cons ((0 + (Znth (1) ((digits_count_by_parity (retval))) (0)) )) (nil))))) ”
  &&  emp)
.

Definition p155_even_odd_count_entail_wit_2_1 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) = 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  emp
|--
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= (w ÷ 10 )) ” 
  &&  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= (w % ( 10 ) )) ” 
  &&  “ ((w % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ ((n1 + 1 ) <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ ((w ÷ 10 ) = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons ((n1 + 1 )) (nil))))) ”
  &&  emp)
  ||
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= (w ÷ 10 )) ” 
  &&  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= (w % ( 10 ) )) ” 
  &&  “ ((w % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ ((n1 + 1 ) <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < (w ÷ 10 )) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity ((w ÷ 10 )))) (0)) )) ((cons (((n1 + 1 ) + (Znth (1) ((digits_count_by_parity ((w ÷ 10 )))) (0)) )) (nil))))) ”
  &&  emp)
.

Definition p155_even_odd_count_entail_wit_2_2 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (((w % ( 10 ) ) % ( 2 ) ) <> 1) ” 
  &&  “ (w > 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (0 < w) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + (Znth (0) ((digits_count_by_parity (w))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity (w))) (0)) )) (nil))))) ”
  &&  emp
|--
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= (w ÷ 10 )) ” 
  &&  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= (w % ( 10 ) )) ” 
  &&  “ ((w % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= (n2 + 1 )) ” 
  &&  “ ((n2 + 1 ) <= 10) ” 
  &&  “ ((w ÷ 10 ) = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons ((n2 + 1 )) ((cons (n1) (nil))))) ”
  &&  emp)
  ||
  (“ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= (w ÷ 10 )) ” 
  &&  “ ((w ÷ 10 ) <= INT_MAX) ” 
  &&  “ (0 <= (w % ( 10 ) )) ” 
  &&  “ ((w % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= (n2 + 1 )) ” 
  &&  “ ((n2 + 1 ) <= 10) ” 
  &&  “ (0 < (w ÷ 10 )) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (((n2 + 1 ) + (Znth (0) ((digits_count_by_parity ((w ÷ 10 )))) (0)) )) ((cons ((n1 + (Znth (1) ((digits_count_by_parity ((w ÷ 10 )))) (0)) )) (nil))))) ”
  &&  emp)
.

Definition p155_even_odd_count_return_wit_1 := 
forall (num_pre: Z) (outv: (@list Z)) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (((retval_2 + (1 * sizeof(INT) ) )) # Int  |-> n1)
  **  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> n2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  EX (data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (outv = (digits_count_by_parity (num_pre))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full data 2 outv )
.

Definition p155_even_odd_count_partial_solve_wit_1_pure := 
forall (num_pre: Z) ,
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
.

Definition p155_even_odd_count_partial_solve_wit_1_aux := 
forall (num_pre: Z) ,
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  emp
|--
  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ”
  &&  emp
.

Definition p155_even_odd_count_partial_solve_wit_1 := p155_even_odd_count_partial_solve_wit_1_pure -> p155_even_odd_count_partial_solve_wit_1_aux.

Definition p155_even_odd_count_partial_solve_wit_2 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) ,
  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  emp
|--
  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  emp
.

Definition p155_even_odd_count_partial_solve_wit_3_pure := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p155_even_odd_count_partial_solve_wit_3_aux := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p155_even_odd_count_partial_solve_wit_3 := p155_even_odd_count_partial_solve_wit_3_pure -> p155_even_odd_count_partial_solve_wit_3_aux.

Definition p155_even_odd_count_partial_solve_wit_4 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Definition p155_even_odd_count_partial_solve_wit_5 := 
forall (num_pre: Z) (n2: Z) (n1: Z) (d: Z) (w: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> n2)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (w <= 0) ” 
  &&  “ (INT_MIN < num_pre) ” 
  &&  “ (num_pre <= INT_MAX) ” 
  &&  “ (0 <= w) ” 
  &&  “ (w <= INT_MAX) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= 9) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 <= 10) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 <= 10) ” 
  &&  “ (w = 0) ” 
  &&  “ ((digits_count_by_parity (num_pre)) = (cons (n2) ((cons (n1) (nil))))) ”
  &&  (((retval_2 + (1 * sizeof(INT) ) )) # Int  |->_)
  **  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> n2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p155_even_odd_count_safety_wit_1 : p155_even_odd_count_safety_wit_1.
Axiom proof_of_p155_even_odd_count_safety_wit_2 : p155_even_odd_count_safety_wit_2.
Axiom proof_of_p155_even_odd_count_safety_wit_3 : p155_even_odd_count_safety_wit_3.
Axiom proof_of_p155_even_odd_count_safety_wit_4 : p155_even_odd_count_safety_wit_4.
Axiom proof_of_p155_even_odd_count_safety_wit_5 : p155_even_odd_count_safety_wit_5.
Axiom proof_of_p155_even_odd_count_safety_wit_6 : p155_even_odd_count_safety_wit_6.
Axiom proof_of_p155_even_odd_count_safety_wit_7 : p155_even_odd_count_safety_wit_7.
Axiom proof_of_p155_even_odd_count_safety_wit_8 : p155_even_odd_count_safety_wit_8.
Axiom proof_of_p155_even_odd_count_safety_wit_9 : p155_even_odd_count_safety_wit_9.
Axiom proof_of_p155_even_odd_count_safety_wit_10 : p155_even_odd_count_safety_wit_10.
Axiom proof_of_p155_even_odd_count_safety_wit_11 : p155_even_odd_count_safety_wit_11.
Axiom proof_of_p155_even_odd_count_safety_wit_12 : p155_even_odd_count_safety_wit_12.
Axiom proof_of_p155_even_odd_count_safety_wit_13 : p155_even_odd_count_safety_wit_13.
Axiom proof_of_p155_even_odd_count_safety_wit_14 : p155_even_odd_count_safety_wit_14.
Axiom proof_of_p155_even_odd_count_safety_wit_15 : p155_even_odd_count_safety_wit_15.
Axiom proof_of_p155_even_odd_count_safety_wit_16 : p155_even_odd_count_safety_wit_16.
Axiom proof_of_p155_even_odd_count_safety_wit_17 : p155_even_odd_count_safety_wit_17.
Axiom proof_of_p155_even_odd_count_safety_wit_18 : p155_even_odd_count_safety_wit_18.
Axiom proof_of_p155_even_odd_count_safety_wit_19 : p155_even_odd_count_safety_wit_19.
Axiom proof_of_p155_even_odd_count_safety_wit_20 : p155_even_odd_count_safety_wit_20.
Axiom proof_of_p155_even_odd_count_safety_wit_21 : p155_even_odd_count_safety_wit_21.
Axiom proof_of_p155_even_odd_count_safety_wit_22 : p155_even_odd_count_safety_wit_22.
Axiom proof_of_p155_even_odd_count_safety_wit_23 : p155_even_odd_count_safety_wit_23.
Axiom proof_of_p155_even_odd_count_safety_wit_24 : p155_even_odd_count_safety_wit_24.
Axiom proof_of_p155_even_odd_count_safety_wit_25 : p155_even_odd_count_safety_wit_25.
Axiom proof_of_p155_even_odd_count_safety_wit_26 : p155_even_odd_count_safety_wit_26.
Axiom proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Axiom proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Axiom proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Axiom proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Axiom proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_1_pure : p155_even_odd_count_partial_solve_wit_1_pure.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_1 : p155_even_odd_count_partial_solve_wit_1.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_2 : p155_even_odd_count_partial_solve_wit_2.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_3_pure : p155_even_odd_count_partial_solve_wit_3_pure.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_3 : p155_even_odd_count_partial_solve_wit_3.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_4 : p155_even_odd_count_partial_solve_wit_4.
Axiom proof_of_p155_even_odd_count_partial_solve_wit_5 : p155_even_odd_count_partial_solve_wit_5.

End VC_Correct.
