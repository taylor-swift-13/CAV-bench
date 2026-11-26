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

(*----- Function p040_triples_sum_to_zero -----*)

Definition p040_triples_sum_to_zero_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth idx xs 0)) /\ ((Znth idx xs 0) <= 715827882))) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p040_triples_sum_to_zero_safety_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (i: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (i: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p040_triples_sum_to_zero_safety_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (j: Z) (i: Z) ,
  “ (j < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (j: Z) (i: Z) ,
  “ (j < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p040_triples_sum_to_zero_safety_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ (k < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((((Znth i xs 0) + (Znth j xs 0) ) + (Znth k xs 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i xs 0) + (Znth j xs 0) ) + (Znth k xs 0) )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ (k < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (((Znth i xs 0) + (Znth j xs 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i xs 0) + (Znth j xs 0) )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ (k < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p040_triples_sum_to_zero_safety_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (i: Z) (j: Z) (k: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < j) ” 
  &&  “ (j < k) ” 
  &&  “ (k < l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k) (xs) (0)) ) = 0) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p040_triples_sum_to_zero_safety_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ ((((Znth i xs 0) + (Znth j xs 0) ) + (Znth k xs 0) ) <> 0) ” 
  &&  “ (k < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_11 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ (k >= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_12 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (j: Z) (i: Z) ,
  “ (j >= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p040_triples_sum_to_zero_safety_wit_13 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (i: Z) ,
  “ (i = l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , (((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p040_triples_sum_to_zero_entail_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth idx_2 xs 0)) /\ ((Znth idx_2 xs 0) <= 715827882))) ”
  &&  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < 0)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (i: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth (idx_2) (xs) (0))) /\ ((Znth (idx_2) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_3: Z) , forall (k0_3: Z) , ((((((0 <= i0_2) /\ (i0_2 < j0_3)) /\ (j0_3 < k0_3)) /\ (k0_3 < l_size_pre)) /\ (i0_2 < i)) -> ((((Znth (i0_2) (xs) (0)) + (Znth (j0_3) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < (i + 1 ))) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (j: Z) (i: Z) ,
  “ (j < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth (idx_2) (xs) (0))) /\ ((Znth (idx_2) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_3: Z) , forall (k0_4: Z) , ((((((0 <= i0_2) /\ (i0_2 < j0_3)) /\ (j0_3 < k0_4)) /\ (k0_4 < l_size_pre)) /\ (i0_2 < i)) -> ((((Znth (i0_2) (xs) (0)) + (Znth (j0_3) (xs) (0)) ) + (Znth (k0_4) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_4: Z) , forall (k0_5: Z) , ((((((i + 1 ) <= j0_4) /\ (j0_4 < k0_5)) /\ (k0_5 < l_size_pre)) /\ (j0_4 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_4) (xs) (0)) ) + (Znth (k0_5) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < (j + 1 ))) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ ((((Znth i xs 0) + (Znth j xs 0) ) + (Znth k xs 0) ) = 0) ” 
  &&  “ (k < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth (idx_2) (xs) (0))) /\ ((Znth (idx_2) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= i) ” 
  &&  “ (i < j) ” 
  &&  “ (j < k) ” 
  &&  “ (k < l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k) (xs) (0)) ) = 0) ”
  &&  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ ((((Znth i xs 0) + (Znth j xs 0) ) + (Znth k xs 0) ) <> 0) ” 
  &&  “ (k < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_3: Z) , ((((j + 1 ) <= k0_3) /\ (k0_3 < (k + 1 ))) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (k: Z) (j: Z) (i: Z) ,
  “ (k >= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j < l_size_pre) ” 
  &&  “ ((j + 1 ) <= k) ” 
  &&  “ (k <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth (idx_2) (xs) (0))) /\ ((Znth (idx_2) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_3: Z) , forall (k0_3: Z) , ((((((0 <= i0_2) /\ (i0_2 < j0_3)) /\ (j0_3 < k0_3)) /\ (k0_3 < l_size_pre)) /\ (i0_2 < i)) -> ((((Znth (i0_2) (xs) (0)) + (Znth (j0_3) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_4: Z) , forall (k0_4: Z) , ((((((i + 1 ) <= j0_4) /\ (j0_4 < k0_4)) /\ (k0_4 < l_size_pre)) /\ (j0_4 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_4) (xs) (0)) ) + (Znth (k0_4) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (k0_5: Z) , ((((j + 1 ) <= k0_5) /\ (k0_5 < k)) -> ((((Znth (i) (xs) (0)) + (Znth (j) (xs) (0)) ) + (Znth (k0_5) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < i)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_2: Z) , forall (k0_2: Z) , ((((((i + 1 ) <= j0_2) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (j0_2 < (j + 1 ))) -> ((((Znth (i) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (j: Z) (i: Z) ,
  “ (j >= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth (idx_2) (xs) (0))) /\ ((Znth (idx_2) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , forall (k0_2: Z) , ((((((0 <= i0_2) /\ (i0_2 < j0_2)) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (i0_2 < i)) -> ((((Znth (i0_2) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ” 
  &&  “ forall (j0_3: Z) , forall (k0_3: Z) , ((((((i + 1 ) <= j0_3) /\ (j0_3 < k0_3)) /\ (k0_3 < l_size_pre)) /\ (j0_3 < j)) -> ((((Znth (i) (xs) (0)) + (Znth (j0_3) (xs) (0)) ) + (Znth (k0_3) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full l_pre l_size_pre xs )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , ((((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) /\ (i0 < (i + 1 ))) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_entail_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (xs: (@list Z)) (i: Z) ,
  “ (i >= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < l_size_pre)) -> (((-715827882) <= (Znth (idx_2) (xs) (0))) /\ ((Znth (idx_2) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , forall (k0_2: Z) , ((((((0 <= i0_2) /\ (i0_2 < j0_2)) /\ (j0_2 < k0_2)) /\ (k0_2 < l_size_pre)) /\ (i0_2 < i)) -> ((((Znth (i0_2) (xs) (0)) + (Znth (j0_2) (xs) (0)) ) + (Znth (k0_2) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
|--
  “ (i = l_size_pre) ” 
  &&  “ ((Zlength (xs)) = l_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < l_size_pre)) -> (((-715827882) <= (Znth (idx) (xs) (0))) /\ ((Znth (idx) (xs) (0)) <= 715827882))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , forall (k0: Z) , (((((0 <= i0) /\ (i0 < j0)) /\ (j0 < k0)) /\ (k0 < l_size_pre)) -> ((((Znth (i0) (xs) (0)) + (Znth (j0) (xs) (0)) ) + (Znth (k0) (xs) (0)) ) <> 0)) ”
  &&  (IntArray.full l_pre l_size_pre xs )
.

Definition p040_triples_sum_to_zero_return_wit_1 := 
