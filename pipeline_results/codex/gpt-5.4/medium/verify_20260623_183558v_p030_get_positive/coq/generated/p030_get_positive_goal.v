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

(*----- Function p030_get_positive -----*)

Definition p030_get_positive_safety_wit_1 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre <= 536870911) ” 
  &&  “ ((Zlength (in_l)) = l_size_pre) ”
  &&  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_2 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre <= 536870911) ” 
  &&  “ ((Zlength (in_l)) = l_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_3 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_4 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth (i - i ) l2 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p030_get_positive_safety_wit_5 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth (i - i ) l2 0) <= 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p030_get_positive_safety_wit_6 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth (i - i ) l2 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  (IntArray.seg l_pre 0 i l1 )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p030_get_positive_safety_wit_7 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_8 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (returnSize_v: Z) (count_addr_v: Z) ,
  “ (returnSize_v = 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < l_size_pre)) -> ((Znth j in_l 0) <= 0)) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  ((( &( "count" ) )) # Int  |-> count_addr_v)
  **  (IntArray.full l_pre l_size_pre in_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_9 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (count <> 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.undef_full retval count )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_10 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (count <> 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval count )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_11 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_3: Z) (k_4: Z) (idxs: (@list Z)) (out_l: (@list Z)) (j: Z) (count: Z) (returnSize_v: Z) (out: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> (((i <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
|--
  “ False ”
.

Definition p030_get_positive_safety_wit_12 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_3: Z) (k_4: Z) (idxs: (@list Z)) (out_l: (@list Z)) (j: Z) (count: Z) (returnSize_v: Z) (out: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> (((i <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_13 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (out_l: (@list Z)) (idxs: (@list Z)) (out: Z) (returnSize_v: Z) (count: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  (IntArray.seg out 0 (j + 1 ) (app (out_l) ((cons ((Znth i in_l 0)) (nil)))) )
  **  (IntArray.undef_seg out (j + 1 ) count )
  **  (IntArray.full l_pre l_size_pre in_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p030_get_positive_safety_wit_14 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_3: Z) (k_4: Z) (idxs: (@list Z)) (out_l: (@list Z)) (j: Z) (count: Z) (returnSize_v: Z) (out: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth (i - i ) l2 0) <= 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> (((i <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p030_get_positive_safety_wit_15 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (out_l: (@list Z)) (idxs: (@list Z)) (out: Z) (returnSize_v: Z) (count: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  (IntArray.seg out 0 (j + 1 ) (app (out_l) ((cons ((Znth i in_l 0)) (nil)))) )
  **  (IntArray.undef_seg out (j + 1 ) count )
  **  (IntArray.full l_pre l_size_pre in_l )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p030_get_positive_entail_wit_1 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre <= 536870911) ” 
  &&  “ ((Zlength (in_l)) = l_size_pre) ”
  &&  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |->_)
|--
  EX (idxs: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (0 = (Zlength (l1))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < 0)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < 0)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < 0)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < 0)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre 0 0 l1 )
  **  (IntArray.seg l_pre 0 l_size_pre l2 )
  **  ((returnSize_pre) # Int  |->_)
.

Definition p030_get_positive_entail_wit_2_1 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs_2: (@list Z)) (count: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth (i - i ) l2_2 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs_2 0)) /\ ((Znth k idxs_2 0) < i)) /\ (0 < (Znth (Znth k idxs_2 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs_2 0) < (Znth k2 idxs_2 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs_2 0) = j))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2_2 )
  **  (IntArray.seg l_pre 0 i l1_2 )
  **  ((returnSize_pre) # Int  |->_)
|--
  EX (idxs: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (in_l = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (count + 1 ))) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < (i + 1 ))) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < (count + 1 ))) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < (count + 1 ))) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < (i + 1 ))) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (count + 1 ))) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre 0 (i + 1 ) l1 )
  **  (IntArray.seg l_pre (i + 1 ) l_size_pre l2 )
  **  ((returnSize_pre) # Int  |->_)
.

Definition p030_get_positive_entail_wit_2_2 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs_2: (@list Z)) (count: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth (i - i ) l2_2 0) <= 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs_2 0)) /\ ((Znth k idxs_2 0) < i)) /\ (0 < (Znth (Znth k idxs_2 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs_2 0) < (Znth k2 idxs_2 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs_2 0) = j))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2_2 )
  **  (IntArray.seg l_pre 0 i l1_2 )
  **  ((returnSize_pre) # Int  |->_)
|--
  EX (idxs: (@list Z))  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (in_l = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < (i + 1 ))) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < (i + 1 ))) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre 0 (i + 1 ) l1 )
  **  (IntArray.seg l_pre (i + 1 ) l_size_pre l2 )
  **  ((returnSize_pre) # Int  |->_)
.

Definition p030_get_positive_entail_wit_3 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (count = 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j_2: Z) , ((((0 <= j_2) /\ (j_2 < i)) /\ (0 < (Znth j_2 in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j_2))) ”
  &&  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  EX (returnSize_v: Z) ,
  “ (returnSize_v = 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < l_size_pre)) -> ((Znth j in_l 0) <= 0)) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.full l_pre l_size_pre in_l )
.

Definition p030_get_positive_entail_wit_4 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_6: Z) (idxs_2: (@list Z)) (count: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) (retval: Z) (k_3: Z) (k_4: Z) ,
  “ (retval <> 0) ” 
  &&  “ (count <> 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs_2))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < count)) -> (((0 <= (Znth k_5 idxs_2 0)) /\ ((Znth k_5 idxs_2 0) < i)) /\ (0 < (Znth (Znth k_5 idxs_2 0) in_l 0)))) ” 
  &&  “ forall (k1_3: Z) , (((0 <= k1_3) /\ (k1_3 < count)) -> forall (k2_3: Z) , (((k1_3 < k2_3) /\ (k2_3 < count)) -> ((Znth k1_3 idxs_2 0) < (Znth k2_3 idxs_2 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_6: Z) , (((0 <= k_6) /\ (k_6 < count)) /\ ((Znth k_6 idxs_2 0) = j))) ”
  &&  (IntArray.undef_full retval count )
  **  (IntArray.seg l_pre 0 i l1_2 )
  **  (IntArray.seg l_pre i l_size_pre l2_2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  EX (idxs: (@list Z))  (out_l: (@list Z))  (returnSize_v: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (0 = (Zlength (l1))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= count) ” 
  &&  “ (0 = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < 0)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) -> (((0 <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < 0)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < 0)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < 0)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < 0)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg l_pre 0 0 l1 )
  **  (IntArray.seg l_pre 0 l_size_pre l2 )
  **  (IntArray.seg retval 0 0 out_l )
  **  (IntArray.undef_seg retval 0 count )
.

Definition p030_get_positive_entail_wit_5 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_4: Z) (k_5: Z) (idxs_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (count: Z) (returnSize_v_2: Z) (out: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth (i - i ) l2 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v_2 = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l_2))) ” 
  &&  “ (count = (Zlength (idxs_2))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((((0 <= (Znth k_2 idxs_2 0)) /\ ((Znth k_2 idxs_2 0) < i)) /\ ((Znth k_2 out_l_2 0) = (Znth (Znth k_2 idxs_2 0) in_l 0))) /\ (0 < (Znth k_2 out_l_2 0)))) ” 
  &&  “ forall (k_3: Z) , (((j <= k_3) /\ (k_3 < count)) -> (((i <= (Znth k_3 idxs_2 0)) /\ ((Znth k_3 idxs_2 0) < l_size_pre)) /\ (0 < (Znth (Znth k_3 idxs_2 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs_2 0) < (Znth k2 idxs_2 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs_2 0) < (Znth k2_2 idxs_2 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < j)) /\ ((Znth k_4 idxs_2 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_5: Z) , (((0 <= k_5) /\ (k_5 < count)) /\ ((Znth k_5 idxs_2 0) = j0_2))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> returnSize_v_2)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg out 0 j out_l_2 )
  **  (IntArray.undef_seg out j count )
|--
  EX (idxs: (@list Z))  (out_l: (@list Z))  (returnSize_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.full l_pre l_size_pre in_l )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
.

Definition p030_get_positive_entail_wit_6_1 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_3: Z) (k_4: Z) (out_l_2: (@list Z)) (idxs_2: (@list Z)) (out: Z) (returnSize_v_2: Z) (count: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (returnSize_v_2 = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l_2))) ” 
  &&  “ (count = (Zlength (idxs_2))) ” 
  &&  “ ((Znth j idxs_2 0) = i) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < j)) -> ((((0 <= (Znth k_5 idxs_2 0)) /\ ((Znth k_5 idxs_2 0) < i)) /\ ((Znth k_5 out_l_2 0) = (Znth (Znth k_5 idxs_2 0) in_l 0))) /\ (0 < (Znth k_5 out_l_2 0)))) ”
  &&  (IntArray.seg out 0 (j + 1 ) (app (out_l_2) ((cons ((Znth i in_l 0)) (nil)))) )
  **  (IntArray.undef_seg out (j + 1 ) count )
  **  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |-> returnSize_v_2)
|--
  EX (idxs: (@list Z))  (out_l: (@list Z))  (returnSize_v: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (in_l = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= count) ” 
  &&  “ ((j + 1 ) = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < (i + 1 ))) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , ((((j + 1 ) <= k_2) /\ (k_2 < count)) -> ((((i + 1 ) <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < (j + 1 ))) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < (j + 1 ))) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < (i + 1 ))) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (j + 1 ))) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg l_pre 0 (i + 1 ) l1 )
  **  (IntArray.seg l_pre (i + 1 ) l_size_pre l2 )
  **  (IntArray.seg out 0 (j + 1 ) out_l )
  **  (IntArray.undef_seg out (j + 1 ) count )
.

Definition p030_get_positive_entail_wit_6_2 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_3: Z) (k_4: Z) (idxs_2: (@list Z)) (out_l_2: (@list Z)) (j: Z) (count: Z) (returnSize_v_2: Z) (out: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth (i - i ) l2_2 0) <= 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v_2 = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l_2))) ” 
  &&  “ (count = (Zlength (idxs_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs_2 0)) /\ ((Znth k idxs_2 0) < i)) /\ ((Znth k out_l_2 0) = (Znth (Znth k idxs_2 0) in_l 0))) /\ (0 < (Znth k out_l_2 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> (((i <= (Znth k_2 idxs_2 0)) /\ ((Znth k_2 idxs_2 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs_2 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs_2 0) < (Znth k2 idxs_2 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs_2 0) < (Znth k2_2 idxs_2 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs_2 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs_2 0) = j0_2))) ”
  &&  (IntArray.seg l_pre i l_size_pre l2_2 )
  **  ((returnSize_pre) # Int  |-> returnSize_v_2)
  **  (IntArray.seg l_pre 0 i l1_2 )
  **  (IntArray.seg out 0 j out_l_2 )
  **  (IntArray.undef_seg out j count )
|--
  EX (idxs: (@list Z))  (out_l: (@list Z))  (returnSize_v: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (in_l = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < (i + 1 ))) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> ((((i + 1 ) <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < (i + 1 ))) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg l_pre 0 (i + 1 ) l1 )
  **  (IntArray.seg l_pre (i + 1 ) l_size_pre l2 )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
.

Definition p030_get_positive_return_wit_1 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (returnSize_v: Z) ,
  “ (returnSize_v = 0) ” 
  &&  “ forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < l_size_pre)) -> ((Znth j_3 in_l 0) <= 0)) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.full l_pre l_size_pre in_l )
|--
  (EX (idxs: (@list Z))  (out_l: (@list Z))  (returnSize_pre_v: Z) ,
  “ (0 <= returnSize_pre_v) ” 
  &&  “ (returnSize_pre_v <= l_size_pre) ” 
  &&  “ (0 < returnSize_pre_v) ” 
  &&  “ ((Zlength (out_l)) = returnSize_pre_v) ” 
  &&  “ ((Zlength (idxs)) = returnSize_pre_v) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < returnSize_pre_v)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < l_size_pre)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < returnSize_pre_v)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < returnSize_pre_v)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < l_size_pre)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < returnSize_pre_v)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |-> returnSize_pre_v)
  **  (IntArray.full 0 returnSize_pre_v out_l ))
  ||
  (EX (returnSize_pre_v_2: Z) ,
  “ (0 <= returnSize_pre_v_2) ” 
  &&  “ (returnSize_pre_v_2 <= l_size_pre) ” 
  &&  “ (returnSize_pre_v_2 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < l_size_pre)) -> ((Znth j_2 in_l 0) <= 0)) ”
  &&  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |-> returnSize_pre_v_2))
.

Definition p030_get_positive_partial_solve_wit_1 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |->_)
|--
  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth (i - i ) l2 0))
  **  (IntArray.missing_i l_pre i i l_size_pre l2 )
  **  (IntArray.seg l_pre 0 i l1 )
  **  ((returnSize_pre) # Int  |->_)
.

Definition p030_get_positive_partial_solve_wit_2_pure := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (count <> 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  “ (count > 0) ”
.

Definition p030_get_positive_partial_solve_wit_2_aux := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_2: Z) (idxs: (@list Z)) (count: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (count <> 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
|--
  “ (count > 0) ” 
  &&  “ (count <> 0) ” 
  &&  “ (i >= l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < count)) -> (((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ (0 < (Znth (Znth k idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < count)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < count)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (j: Z) , ((((0 <= j) /\ (j < i)) /\ (0 < (Znth j in_l 0))) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < count)) /\ ((Znth k_2 idxs 0) = j))) ”
  &&  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> count)
.

Definition p030_get_positive_partial_solve_wit_2 := p030_get_positive_partial_solve_wit_2_pure -> p030_get_positive_partial_solve_wit_2_aux.

Definition p030_get_positive_partial_solve_wit_3 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (k_3: Z) (k_4: Z) (idxs: (@list Z)) (out_l: (@list Z)) (j: Z) (count: Z) (returnSize_v: Z) (out: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> (((i <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg l_pre i l_size_pre l2 )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
|--
  “ (i < l_size_pre) ” 
  &&  “ (in_l = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ” 
  &&  “ forall (k_2: Z) , (((j <= k_2) /\ (k_2 < count)) -> (((i <= (Znth k_2 idxs 0)) /\ ((Znth k_2 idxs 0) < l_size_pre)) /\ (0 < (Znth (Znth k_2 idxs 0) in_l 0)))) ” 
  &&  “ forall (k1: Z) , (((0 <= k1) /\ (k1 < j)) -> forall (k2: Z) , (((k1 < k2) /\ (k2 < j)) -> ((Znth k1 idxs 0) < (Znth k2 idxs 0)))) ” 
  &&  “ forall (k1_2: Z) , (((0 <= k1_2) /\ (k1_2 < count)) -> forall (k2_2: Z) , (((k1_2 < k2_2) /\ (k2_2 < count)) -> ((Znth k1_2 idxs 0) < (Znth k2_2 idxs 0)))) ” 
  &&  “ forall (j0: Z) , ((((0 <= j0) /\ (j0 < i)) /\ (0 < (Znth j0 in_l 0))) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) /\ ((Znth k_3 idxs 0) = j0))) ” 
  &&  “ forall (j0_2: Z) , ((((0 <= j0_2) /\ (j0_2 < l_size_pre)) /\ (0 < (Znth j0_2 in_l 0))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < count)) /\ ((Znth k_4 idxs 0) = j0_2))) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth (i - i ) l2 0))
  **  (IntArray.missing_i l_pre i i l_size_pre l2 )
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg l_pre 0 i l1 )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
.

Definition p030_get_positive_partial_solve_wit_4 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (out_l: (@list Z)) (idxs: (@list Z)) (out: Z) (returnSize_v: Z) (count: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.full l_pre l_size_pre in_l )
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
|--
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i in_l 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre in_l )
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
.

Definition p030_get_positive_partial_solve_wit_5 := 
forall (returnSize_pre: Z) (l_size_pre: Z) (l_pre: Z) (in_l: (@list Z)) (out_l: (@list Z)) (idxs: (@list Z)) (out: Z) (returnSize_v: Z) (count: Z) (i: Z) (j: Z) ,
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg out 0 j out_l )
  **  (IntArray.undef_seg out j count )
|--
  “ (out <> 0) ” 
  &&  “ (returnSize_v = count) ” 
  &&  “ (0 < count) ” 
  &&  “ (count <= l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < count) ” 
  &&  “ (j = (Zlength (out_l))) ” 
  &&  “ (count = (Zlength (idxs))) ” 
  &&  “ ((Znth j idxs 0) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((((0 <= (Znth k idxs 0)) /\ ((Znth k idxs 0) < i)) /\ ((Znth k out_l 0) = (Znth (Znth k idxs 0) in_l 0))) /\ (0 < (Znth k out_l 0)))) ”
  &&  (((out + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out (j + 1 ) count )
  **  (IntArray.full l_pre l_size_pre in_l )
  **  ((returnSize_pre) # Int  |-> returnSize_v)
  **  (IntArray.seg out 0 j out_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p030_get_positive_safety_wit_1 : p030_get_positive_safety_wit_1.
Axiom proof_of_p030_get_positive_safety_wit_2 : p030_get_positive_safety_wit_2.
Axiom proof_of_p030_get_positive_safety_wit_3 : p030_get_positive_safety_wit_3.
Axiom proof_of_p030_get_positive_safety_wit_4 : p030_get_positive_safety_wit_4.
Axiom proof_of_p030_get_positive_safety_wit_5 : p030_get_positive_safety_wit_5.
Axiom proof_of_p030_get_positive_safety_wit_6 : p030_get_positive_safety_wit_6.
Axiom proof_of_p030_get_positive_safety_wit_7 : p030_get_positive_safety_wit_7.
Axiom proof_of_p030_get_positive_safety_wit_8 : p030_get_positive_safety_wit_8.
Axiom proof_of_p030_get_positive_safety_wit_9 : p030_get_positive_safety_wit_9.
Axiom proof_of_p030_get_positive_safety_wit_10 : p030_get_positive_safety_wit_10.
Axiom proof_of_p030_get_positive_safety_wit_11 : p030_get_positive_safety_wit_11.
Axiom proof_of_p030_get_positive_safety_wit_12 : p030_get_positive_safety_wit_12.
Axiom proof_of_p030_get_positive_safety_wit_13 : p030_get_positive_safety_wit_13.
Axiom proof_of_p030_get_positive_safety_wit_14 : p030_get_positive_safety_wit_14.
Axiom proof_of_p030_get_positive_safety_wit_15 : p030_get_positive_safety_wit_15.
Axiom proof_of_p030_get_positive_entail_wit_1 : p030_get_positive_entail_wit_1.
Axiom proof_of_p030_get_positive_entail_wit_2_1 : p030_get_positive_entail_wit_2_1.
Axiom proof_of_p030_get_positive_entail_wit_2_2 : p030_get_positive_entail_wit_2_2.
Axiom proof_of_p030_get_positive_entail_wit_3 : p030_get_positive_entail_wit_3.
Axiom proof_of_p030_get_positive_entail_wit_4 : p030_get_positive_entail_wit_4.
Axiom proof_of_p030_get_positive_entail_wit_5 : p030_get_positive_entail_wit_5.
Axiom proof_of_p030_get_positive_entail_wit_6_1 : p030_get_positive_entail_wit_6_1.
Axiom proof_of_p030_get_positive_entail_wit_6_2 : p030_get_positive_entail_wit_6_2.
Axiom proof_of_p030_get_positive_return_wit_1 : p030_get_positive_return_wit_1.
Axiom proof_of_p030_get_positive_partial_solve_wit_1 : p030_get_positive_partial_solve_wit_1.
Axiom proof_of_p030_get_positive_partial_solve_wit_2_pure : p030_get_positive_partial_solve_wit_2_pure.
Axiom proof_of_p030_get_positive_partial_solve_wit_2 : p030_get_positive_partial_solve_wit_2.
Axiom proof_of_p030_get_positive_partial_solve_wit_3 : p030_get_positive_partial_solve_wit_3.
Axiom proof_of_p030_get_positive_partial_solve_wit_4 : p030_get_positive_partial_solve_wit_4.
Axiom proof_of_p030_get_positive_partial_solve_wit_5 : p030_get_positive_partial_solve_wit_5.

End VC_Correct.
