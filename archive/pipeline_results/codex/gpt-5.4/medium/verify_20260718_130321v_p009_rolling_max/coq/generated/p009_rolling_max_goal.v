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

(*----- Function p009_rolling_max -----*)

Definition p009_rolling_max_safety_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <> (-9223372036854775808)) ”
.

Definition p009_rolling_max_safety_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= 2147483648) ”
.

Definition p009_rolling_max_safety_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((( &( "max" ) )) # Int  |-> (INT_MIN))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p009_rolling_max_safety_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (out_l) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "max" ) )) # Int  |-> (Znth i numbers_l 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_5 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) <= max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (out_l) ((cons (max) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_entail_wit_1 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ ((0 = 0) -> ((INT_MIN) = (INT_MIN))) ” 
  &&  “ ((0 < 0) -> (exists (j: Z) , (((0 <= j) /\ (j < 0)) /\ ((INT_MIN) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < 0)) -> ((Znth j_2 numbers_l 0) <= (INT_MIN))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 0 out_l )
  **  (IntArray.undef_seg out_pre 0 out_size_pre )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (((INT_MIN <= (Znth 0 numbers_l 0)) /\ ((Znth 0 numbers_l 0) <= INT_MAX)) /\ ((INT_MIN <= (Znth (numbers_size_pre - 1 ) numbers_l 0)) /\ ((Znth (numbers_size_pre - 1 ) numbers_l 0) <= INT_MAX))) ”
  &&  emp
).

Definition p009_rolling_max_entail_wit_1_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  ((Zlength ((@nil Z))) = 0)
.

Definition p009_rolling_max_entail_wit_1_split_goal_2 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : ((Zlength (numbers_l)) = numbers_size_pre)) ,
  (((INT_MIN <= (Znth 0 numbers_l 0)) /\ ((Znth 0 numbers_l 0) <= INT_MAX)) /\ ((INT_MIN <= (Znth (numbers_size_pre - 1 ) numbers_l 0)) /\ ((Znth (numbers_size_pre - 1 ) numbers_l 0) <= INT_MAX)))
.

Definition p009_rolling_max_entail_wit_2_1 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (out_l_2) ((cons ((Znth i numbers_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ (((i + 1 ) = 0) -> ((Znth i numbers_l 0) = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> (exists (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) /\ ((Znth i numbers_l 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (i + 1 ))) -> ((Znth j_2 numbers_l 0) <= (Znth i numbers_l 0))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 (i + 1 ) out_l )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> (exists (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) /\ ((Znth i numbers_l 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (i + 1 ))) -> ((Znth j_2 numbers_l 0) <= (Znth i numbers_l 0))))) ” 
  &&  “ ((Zlength ((app (out_l_2) ((cons ((Znth i numbers_l 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p009_rolling_max_entail_wit_2_1_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  ((0 < (i + 1 )) -> (exists (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) /\ ((Znth i numbers_l 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (i + 1 ))) -> ((Znth j_2 numbers_l 0) <= (Znth i numbers_l 0)))))
.

Definition p009_rolling_max_entail_wit_2_1_split_goal_2 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  ((Zlength ((app (out_l_2) ((cons ((Znth i numbers_l 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition p009_rolling_max_entail_wit_2_2 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) <= max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (out_l_2) ((cons (max) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ (((i + 1 ) = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> (exists (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (i + 1 ))) -> ((Znth j_2 numbers_l 0) <= max)))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 (i + 1 ) out_l )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) <= max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> (exists (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (i + 1 ))) -> ((Znth j_2 numbers_l 0) <= max)))) ” 
  &&  “ ((Zlength ((app (out_l_2) ((cons (max) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p009_rolling_max_entail_wit_2_2_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) <= max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  ((0 < (i + 1 )) -> (exists (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (i + 1 ))) -> ((Znth j_2 numbers_l 0) <= max))))
.

Definition p009_rolling_max_entail_wit_2_2_split_goal_2 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) <= max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  ((Zlength ((app (out_l_2) ((cons (max) ((@nil Z))))))) = (i + 1 ))
.

Definition p009_rolling_max_return_wit_1 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (j_5: Z) (max: Z) (out_l_2: (@list Z)) (i_2: Z) (PreH1 : (i_2 >= numbers_size_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= numbers_size_pre)) (PreH4 : (out_size_pre = numbers_size_pre)) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH7 : ((Zlength (out_l_2)) = i_2)) (PreH8 : ((i_2 = 0) -> (max = (INT_MIN)))) (PreH9 : ((0 < i_2) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i_2)) /\ (max = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i_2)) -> ((Znth j_4 numbers_l 0) <= max))))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i_2)) -> (exists (j_5: Z) , (((0 <= j_5) /\ (j_5 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_5 numbers_l 0))) /\ forall (j_6: Z) , (((0 <= j_6) /\ (j_6 <= k_2)) -> ((Znth j_6 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i_2 out_l_2 )
  **  (IntArray.undef_seg out_pre i_2 out_size_pre )
|--
  EX (out_l: (@list Z)) ,
  “ (out_pre = out_pre) ” 
  &&  “ ((Zlength (out_l)) = numbers_size_pre) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < numbers_size_pre)) -> (exists (j: Z) , (((0 <= j) /\ (j <= i)) /\ ((Znth i out_l 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= i)) -> ((Znth j_2 numbers_l 0) <= (Znth i out_l 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.full out_pre out_size_pre out_l )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (j_5: Z) (max: Z) (out_l_2: (@list Z)) (i_2: Z) (PreH1 : (i_2 >= numbers_size_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= numbers_size_pre)) (PreH4 : (out_size_pre = numbers_size_pre)) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH7 : ((Zlength (out_l_2)) = i_2)) (PreH8 : ((i_2 = 0) -> (max = (INT_MIN)))) (PreH9 : ((0 < i_2) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i_2)) /\ (max = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i_2)) -> ((Znth j_4 numbers_l 0) <= max))))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i_2)) -> (exists (j_5: Z) , (((0 <= j_5) /\ (j_5 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_5 numbers_l 0))) /\ forall (j_6: Z) , (((0 <= j_6) /\ (j_6 <= k_2)) -> ((Znth j_6 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  TT && emp 
|--
  “ ((exists (j: Z) , (((0 <= j) /\ (j <= 0)) /\ ((Znth 0 out_l_2 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= 0)) -> ((Znth j_2 numbers_l 0) <= (Znth 0 out_l_2 0)))) /\ (exists (j: Z) , (((0 <= j) /\ (j <= (numbers_size_pre - 1 ))) /\ ((Znth (numbers_size_pre - 1 ) out_l_2 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= (numbers_size_pre - 1 ))) -> ((Znth j_2 numbers_l 0) <= (Znth (numbers_size_pre - 1 ) out_l_2 0))))) ” 
  &&  “ ((Zlength (out_l_2)) = numbers_size_pre) ”
  &&  emp
).

Definition p009_rolling_max_return_wit_1_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (j_5: Z) (max: Z) (out_l_2: (@list Z)) (i_2: Z) (PreH1 : (i_2 >= numbers_size_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= numbers_size_pre)) (PreH4 : (out_size_pre = numbers_size_pre)) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH7 : ((Zlength (out_l_2)) = i_2)) (PreH8 : ((i_2 = 0) -> (max = (INT_MIN)))) (PreH9 : ((0 < i_2) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i_2)) /\ (max = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i_2)) -> ((Znth j_4 numbers_l 0) <= max))))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i_2)) -> (exists (j_5: Z) , (((0 <= j_5) /\ (j_5 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_5 numbers_l 0))) /\ forall (j_6: Z) , (((0 <= j_6) /\ (j_6 <= k_2)) -> ((Znth j_6 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  ((exists (j: Z) , (((0 <= j) /\ (j <= 0)) /\ ((Znth 0 out_l_2 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= 0)) -> ((Znth j_2 numbers_l 0) <= (Znth 0 out_l_2 0)))) /\ (exists (j: Z) , (((0 <= j) /\ (j <= (numbers_size_pre - 1 ))) /\ ((Znth (numbers_size_pre - 1 ) out_l_2 0) = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= (numbers_size_pre - 1 ))) -> ((Znth j_2 numbers_l 0) <= (Znth (numbers_size_pre - 1 ) out_l_2 0)))))
.

Definition p009_rolling_max_return_wit_1_split_goal_2 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (numbers_l: (@list Z)) (j_3: Z) (j_5: Z) (max: Z) (out_l_2: (@list Z)) (i_2: Z) (PreH1 : (i_2 >= numbers_size_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= numbers_size_pre)) (PreH4 : (out_size_pre = numbers_size_pre)) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH7 : ((Zlength (out_l_2)) = i_2)) (PreH8 : ((i_2 = 0) -> (max = (INT_MIN)))) (PreH9 : ((0 < i_2) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i_2)) /\ (max = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i_2)) -> ((Znth j_4 numbers_l 0) <= max))))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i_2)) -> (exists (j_5: Z) , (((0 <= j_5) /\ (j_5 <= k_2)) /\ ((Znth k_2 out_l_2 0) = (Znth j_5 numbers_l 0))) /\ forall (j_6: Z) , (((0 <= j_6) /\ (j_6 <= k_2)) -> ((Znth j_6 numbers_l 0) <= (Znth k_2 out_l_2 0)))))) ,
  ((Zlength (out_l_2)) = numbers_size_pre)
.

Definition p009_rolling_max_partial_solve_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= numbers_size_pre)) (PreH4 : (out_size_pre = numbers_size_pre)) (PreH5 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : ((i = 0) -> (max = (INT_MIN)))) (PreH9 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max)))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (((numbers_pre + (i * sizeof(INT)))) # Int  |-> (Znth i numbers_l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i numbers_l 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max)))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (((numbers_pre + (i * sizeof(INT)))) # Int  |-> (Znth i numbers_l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) > max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i numbers_l 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max)))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (((out_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
.

Definition p009_rolling_max_partial_solve_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_l: (@list Z)) (j: Z) (j_3: Z) (max: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i numbers_l 0) <= max)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : (out_size_pre = numbers_size_pre)) (PreH6 : ((Zlength (numbers_l)) = numbers_size_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX)))) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : ((i = 0) -> (max = (INT_MIN)))) (PreH10 : ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max))))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i numbers_l 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_l)) = numbers_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < numbers_size_pre)) -> ((INT_MIN <= (Znth k numbers_l 0)) /\ ((Znth k numbers_l 0) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (exists (j: Z) , (((0 <= j) /\ (j < i)) /\ (max = (Znth j numbers_l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < i)) -> ((Znth j_2 numbers_l 0) <= max)))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k_2)) /\ ((Znth k_2 out_l 0) = (Znth j_3 numbers_l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k_2)) -> ((Znth j_4 numbers_l 0) <= (Znth k_2 out_l 0))))) ”
  &&  (((out_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_l )
  **  (IntArray.seg out_pre 0 i out_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p009_rolling_max_safety_wit_1 : p009_rolling_max_safety_wit_1.
Axiom proof_of_p009_rolling_max_safety_wit_2 : p009_rolling_max_safety_wit_2.
Axiom proof_of_p009_rolling_max_safety_wit_3 : p009_rolling_max_safety_wit_3.
Axiom proof_of_p009_rolling_max_safety_wit_4 : p009_rolling_max_safety_wit_4.
Axiom proof_of_p009_rolling_max_safety_wit_5 : p009_rolling_max_safety_wit_5.
Axiom proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Axiom proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Axiom proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Axiom proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Axiom proof_of_p009_rolling_max_partial_solve_wit_1 : p009_rolling_max_partial_solve_wit_1.
Axiom proof_of_p009_rolling_max_partial_solve_wit_2 : p009_rolling_max_partial_solve_wit_2.
Axiom proof_of_p009_rolling_max_partial_solve_wit_3 : p009_rolling_max_partial_solve_wit_3.
Axiom proof_of_p009_rolling_max_partial_solve_wit_4 : p009_rolling_max_partial_solve_wit_4.

End VC_Correct.
