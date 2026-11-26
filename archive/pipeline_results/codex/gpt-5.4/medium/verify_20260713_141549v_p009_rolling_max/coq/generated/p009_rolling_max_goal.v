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

(*----- Function p009_rolling_max -----*)

Definition p009_rolling_max_safety_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <> (-9223372036854775808)) ”
.

Definition p009_rolling_max_safety_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= 2147483648) ”
.

Definition p009_rolling_max_safety_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) ,
  ((( &( "max" ) )) # Int  |-> (INT_MIN))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p009_rolling_max_safety_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (l_prefix) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "max" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_5 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (l_prefix) ((cons (v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  ((( &( "max" ) )) # Int  |-> v)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_entail_wit_1 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  EX (l_prefix: (@list Z)) ,
  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = 0) ” 
  &&  “ ((0 = 0) -> ((INT_MIN) = (INT_MIN))) ” 
  &&  “ ((0 < 0) -> ((INT_MIN) = (Znth (0 - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 0 l_prefix )
  **  (IntArray.undef_seg out_pre 0 out_size_pre )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
  &&  emp
).

Definition p009_rolling_max_entail_wit_1_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre < INT_MAX)) (PreH3 : (out_size_pre = numbers_size_pre)) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition p009_rolling_max_entail_wit_2_1 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (l_prefix_2) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  EX (l_prefix: (@list Z)) ,
  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = (i + 1 )) ” 
  &&  “ (((i + 1 ) = 0) -> ((Znth i l 0) = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> ((Znth i l 0) = (Znth ((i + 1 ) - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 (i + 1 ) l_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> ((Znth i l 0) = (Znth ((i + 1 ) - 1 ) (app (l_prefix_2) ((cons ((Znth i l 0)) ((@nil Z))))) 0))) ” 
  &&  “ ((Zlength ((app (l_prefix_2) ((cons ((Znth i l 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p009_rolling_max_entail_wit_2_1_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> ((Znth i l 0) = (Znth ((i + 1 ) - 1 ) (app (l_prefix_2) ((cons ((Znth i l 0)) ((@nil Z))))) 0))) ”
.

Definition p009_rolling_max_entail_wit_2_1_split_goal_2 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (l_prefix_2) ((cons ((Znth i l 0)) ((@nil Z))))))) = (i + 1 )) ”
.

Definition p009_rolling_max_entail_wit_2_2 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app (l_prefix_2) ((cons (v) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre l )
|--
  EX (l_prefix: (@list Z)) ,
  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = (i + 1 )) ” 
  &&  “ (((i + 1 ) = 0) -> (v = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> (v = (Znth ((i + 1 ) - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 (i + 1 ) l_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
) \/
(
forall (out_size_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> (v = (Znth ((i + 1 ) - 1 ) (app (l_prefix_2) ((cons (v) ((@nil Z))))) 0))) ” 
  &&  “ ((Zlength ((app (l_prefix_2) ((cons (v) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p009_rolling_max_entail_wit_2_2_split_goal_1 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  TT && emp 
|--
  “ ((0 < (i + 1 )) -> (v = (Znth ((i + 1 ) - 1 ) (app (l_prefix_2) ((cons (v) ((@nil Z))))) 0))) ”
.

Definition p009_rolling_max_entail_wit_2_2_split_goal_2 := 
forall (out_size_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (l_prefix_2: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix_2)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix_2 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix_2 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix_2 0)))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (l_prefix_2) ((cons (v) ((@nil Z))))))) = (i + 1 )) ”
.

Definition p009_rolling_max_return_wit_1 := 
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (j_3: Z) (l_prefix: (@list Z)) (i_2: Z) (v: Z) (PreH1 : (i_2 >= numbers_size_pre)) (PreH2 : (out_size_pre = numbers_size_pre)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 <= numbers_size_pre)) (PreH5 : ((Zlength (l_prefix)) = i_2)) (PreH6 : ((i_2 = 0) -> (v = (INT_MIN)))) (PreH7 : ((0 < i_2) -> (v = (Znth (i_2 - 1 ) l_prefix 0)))) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k)) /\ ((Znth k l_prefix 0) = (Znth j_3 l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k)) -> ((Znth j_4 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i_2 l_prefix )
  **  (IntArray.undef_seg out_pre i_2 out_size_pre )
|--
  EX (l_out: (@list Z)) ,
  “ ((Zlength (l_out)) = numbers_size_pre) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < numbers_size_pre)) -> (exists (j: Z) , (((0 <= j) /\ (j <= i)) /\ ((Znth i l_out 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= i)) -> ((Znth j_2 l 0) <= (Znth i l_out 0))))) ” 
  &&  “ (out_pre = out_pre) ”
  &&  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.full out_pre out_size_pre l_out )
) \/
(
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (l: (@list Z)) (j: Z) (j_3: Z) (l_prefix: (@list Z)) (i_2: Z) (v: Z) (PreH1 : (i_2 >= numbers_size_pre)) (PreH2 : (out_size_pre = numbers_size_pre)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 <= numbers_size_pre)) (PreH5 : ((Zlength (l_prefix)) = i_2)) (PreH6 : ((i_2 = 0) -> (v = (INT_MIN)))) (PreH7 : ((0 < i_2) -> (v = (Znth (i_2 - 1 ) l_prefix 0)))) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i_2)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= k)) /\ ((Znth k l_prefix 0) = (Znth j_3 l 0))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= k)) -> ((Znth j_4 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.seg out_pre 0 i_2 l_prefix )
|--
  EX (l_out: (@list Z)) ,
  “ ((Zlength (l_out)) = numbers_size_pre) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < numbers_size_pre)) -> (exists (j: Z) , (((0 <= j) /\ (j <= i)) /\ ((Znth i l_out 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= i)) -> ((Znth j_2 l 0) <= (Znth i l_out 0))))) ”
  &&  (IntArray.full out_pre out_size_pre l_out )
).

Definition p009_rolling_max_partial_solve_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix: (@list Z)) (i: Z) (v: Z) (PreH1 : (i < numbers_size_pre)) (PreH2 : (out_size_pre = numbers_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= numbers_size_pre)) (PreH5 : ((Zlength (l_prefix)) = i)) (PreH6 : ((i = 0) -> (v = (INT_MIN)))) (PreH7 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0)))) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = i) ” 
  &&  “ ((i = 0) -> (v = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i l 0) > v) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = i) ” 
  &&  “ ((i = 0) -> (v = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) > v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i l 0) > v) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = i) ” 
  &&  “ ((i = 0) -> (v = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
.

Definition p009_rolling_max_partial_solve_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (l: (@list Z)) (j: Z) (l_prefix: (@list Z)) (i: Z) (v: Z) (PreH1 : ((Znth i l 0) <= v)) (PreH2 : (i < numbers_size_pre)) (PreH3 : (out_size_pre = numbers_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size_pre)) (PreH6 : ((Zlength (l_prefix)) = i)) (PreH7 : ((i = 0) -> (v = (INT_MIN)))) (PreH8 : ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0)))) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0)))))) ,
  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i l 0) <= v) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (l_prefix)) = i) ” 
  &&  “ ((i = 0) -> (v = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (v = (Znth (i - 1 ) l_prefix 0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= k)) /\ ((Znth k l_prefix 0) = (Znth j l 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= k)) -> ((Znth j_2 l 0) <= (Znth k l_prefix 0))))) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre l )
  **  (IntArray.seg out_pre 0 i l_prefix )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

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
