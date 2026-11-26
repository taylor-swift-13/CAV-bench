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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ”
  &&  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <> (-9223372036854775808)) ”
.

Definition p009_rolling_max_safety_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ”
  &&  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= 2147483648) ”
.

Definition p009_rolling_max_safety_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ”
  &&  ((( &( "max" ) )) # Int  |-> (INT_MIN))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p009_rolling_max_safety_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) > cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix) ((cons ((Znth i numbers_lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  ((( &( "max" ) )) # Int  |-> (Znth i numbers_lv 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_5 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) <= cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix) ((cons (cur_max) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  ((( &( "max" ) )) # Int  |-> cur_max)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_entail_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = 0) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < 0)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((0 = 0) -> ((INT_MIN) = (INT_MIN))) ” 
  &&  “ ((0 < 0) -> ((((Znth ((0 - 1 )) (out_prefix) (0)) = (INT_MIN)) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < 0)) /\ ((INT_MIN) = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < 0)) -> ((Znth (j_4) (numbers_lv) (0)) <= (INT_MIN))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 0 out_prefix )
  **  (IntArray.undef_seg out_pre 0 out_size_pre )
.

Definition p009_rolling_max_entail_wit_2_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix_2: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) <= cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix_2) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix_2) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix_2) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix_2) ((cons (cur_max) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < (i + 1 ))) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ (((i + 1 ) = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> ((((Znth (((i + 1 ) - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < (i + 1 ))) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < (i + 1 ))) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
.

Definition p009_rolling_max_entail_wit_2_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix_2: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) > cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix_2) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix_2) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix_2) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix_2) ((cons ((Znth i numbers_lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < (i + 1 ))) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ (((i + 1 ) = 0) -> ((Znth i numbers_lv 0) = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> ((((Znth (((i + 1 ) - 1 )) (out_prefix) (0)) = (Znth i numbers_lv 0)) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < (i + 1 ))) /\ ((Znth i numbers_lv 0) = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < (i + 1 ))) -> ((Znth (j_4) (numbers_lv) (0)) <= (Znth i numbers_lv 0))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
.

Definition p009_rolling_max_return_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (j_5: Z) (out_prefix: (@list Z)) (i_2: Z) (cur_max: Z) ,
  “ (i_2 >= numbers_size_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i_2) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i_2)) -> (exists (j_3: Z) , (((0 <= j_3) /\ (j_3 <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j_3) (numbers_lv) (0)))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 <= idx_2)) -> ((Znth (j_4) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i_2 = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i_2) -> ((((Znth ((i_2 - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_5: Z) , (((0 <= j_5) /\ (j_5 < i_2)) /\ (cur_max = (Znth (j_5) (numbers_lv) (0))))) /\ forall (j_6: Z) , (((0 <= j_6) /\ (j_6 < i_2)) -> ((Znth (j_6) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i_2 out_prefix )
  **  (IntArray.undef_seg out_pre i_2 out_size_pre )
|--
  EX (out_lv: (@list Z)) ,
  “ ((Zlength (out_lv)) = numbers_size_pre) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < numbers_size_pre)) -> (exists (j: Z) , (((0 <= j) /\ (j <= i)) /\ ((Znth i out_lv 0) = (Znth j numbers_lv 0))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= i)) -> ((Znth j_2 numbers_lv 0) <= (Znth i out_lv 0))))) ” 
  &&  “ (out_pre = out_pre) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.full out_pre out_size_pre out_lv )
.

Definition p009_rolling_max_partial_solve_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix: (@list Z)) (i: Z) (cur_max: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i numbers_lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) > cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i numbers_lv 0) > cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i numbers_lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) <= cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i numbers_lv 0) <= cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
.

Definition p009_rolling_max_partial_solve_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (numbers_lv: (@list Z)) (j: Z) (j_3: Z) (out_prefix: (@list Z)) (i: Z) (cur_max: Z) ,
  “ ((Znth i numbers_lv 0) > cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i numbers_lv 0) > cur_max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ ((Zlength (numbers_lv)) = numbers_size_pre) ” 
  &&  “ forall (idx: Z) , (((0 <= idx) /\ (idx < numbers_size_pre)) -> ((INT_MIN <= (Znth (idx) (numbers_lv) (0))) /\ ((Znth (idx) (numbers_lv) (0)) <= INT_MAX))) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (idx_2: Z) , (((0 <= idx_2) /\ (idx_2 < i)) -> (exists (j: Z) , (((0 <= j) /\ (j <= idx_2)) /\ ((Znth (idx_2) (out_prefix) (0)) = (Znth (j) (numbers_lv) (0)))) /\ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 <= idx_2)) -> ((Znth (j_2) (numbers_lv) (0)) <= (Znth (idx_2) (out_prefix) (0)))))) ” 
  &&  “ ((i = 0) -> (cur_max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> ((((Znth ((i - 1 )) (out_prefix) (0)) = cur_max) /\ exists (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) /\ (cur_max = (Znth (j_3) (numbers_lv) (0))))) /\ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < i)) -> ((Znth (j_4) (numbers_lv) (0)) <= cur_max)))) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre numbers_lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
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
