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
Require Import gt_long_array.
Require Import p114_minSubArraySum.
Local Open Scope sac.
From SimpleC.EE.CAV.ground_truth_p114_minSubArraySum Require Import long_array_strategy_goal.
From SimpleC.EE.CAV.ground_truth_p114_minSubArraySum Require Import long_array_strategy_proof.

(*----- Function p114_minSubArraySum -----*)

Definition p114_minSubArraySum_safety_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  ((( &( "min" ) )) # Int64  |->_)
  **  ((( &( "current" ) )) # Int64  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p114_minSubArraySum_safety_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "min" ) )) # Int64  |->_)
  **  ((( &( "current" ) )) # Int64  |-> (Znth 0 nums_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p114_minSubArraySum_safety_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "min" ) )) # Int64  |-> (Znth 0 nums_l 0))
  **  ((( &( "current" ) )) # Int64  |-> (Znth 0 nums_l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p114_minSubArraySum_safety_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (i < nums_size_pre)) (PreH2 : (1 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (nums_l)))) (PreH5 : (problem_114_pre nums_l )) (PreH6 : (kadane_int64_range nums_l )) (PreH7 : (1 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH10 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  ((( &( "min" ) )) # Int64  |-> min)
  **  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p114_minSubArraySum_safety_wit_5 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (current < 0)) (PreH2 : (i < nums_size_pre)) (PreH3 : (1 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (nums_l)))) (PreH6 : (problem_114_pre nums_l )) (PreH7 : (kadane_int64_range nums_l )) (PreH8 : (1 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH11 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  ((( &( "min" ) )) # Int64  |-> min)
|--
  “ ((current + (Znth i nums_l 0) ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= (current + (Znth i nums_l 0) )) ”
) \/
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (current < 0)) (PreH2 : (i < nums_size_pre)) (PreH3 : (1 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (nums_l)))) (PreH6 : (problem_114_pre nums_l )) (PreH7 : (kadane_int64_range nums_l )) (PreH8 : (1 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH11 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  ((( &( "min" ) )) # Int64  |-> min)
|--
  “ ((current + (Znth i nums_l 0) ) <= INT64_MAX) ” 
  &&  “ ((INT64_MIN) <= (current + (Znth i nums_l 0) )) ”
).

Definition p114_minSubArraySum_safety_wit_5_split_goal_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (current < 0)) (PreH2 : (i < nums_size_pre)) (PreH3 : (1 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (nums_l)))) (PreH6 : (problem_114_pre nums_l )) (PreH7 : (kadane_int64_range nums_l )) (PreH8 : (1 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH11 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  ((( &( "min" ) )) # Int64  |-> min)
|--
  “ ((current + (Znth i nums_l 0) ) <= INT64_MAX) ”
.

Definition p114_minSubArraySum_safety_wit_5_split_goal_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (current < 0)) (PreH2 : (i < nums_size_pre)) (PreH3 : (1 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (nums_l)))) (PreH6 : (problem_114_pre nums_l )) (PreH7 : (kadane_int64_range nums_l )) (PreH8 : (1 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH11 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  ((( &( "min" ) )) # Int64  |-> min)
|--
  “ ((INT64_MIN) <= (current + (Znth i nums_l 0) )) ”
.

Definition p114_minSubArraySum_safety_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) < min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> (current + (Znth i nums_l 0) ))
  **  ((( &( "min" ) )) # Int64  |-> (current + (Znth i nums_l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p114_minSubArraySum_safety_wit_7 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) < min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> (Znth i nums_l 0))
  **  ((( &( "min" ) )) # Int64  |-> (Znth i nums_l 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p114_minSubArraySum_safety_wit_8 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) >= min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> (current + (Znth i nums_l 0) ))
  **  ((( &( "min" ) )) # Int64  |-> min)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p114_minSubArraySum_safety_wit_9 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) >= min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int64  |-> (Znth i nums_l 0))
  **  ((( &( "min" ) )) # Int64  |-> min)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p114_minSubArraySum_entail_wit_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= nums_size_pre) ” 
  &&  “ ((Znth 0 nums_l 0) = (min_suffix_prefix (1) (nums_l))) ” 
  &&  “ ((Znth 0 nums_l 0) = (min_subarray_prefix (1) (nums_l))) ”
  &&  (LongArray.full nums_pre nums_size_pre nums_l )
) \/
(
forall (nums_size_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  TT && emp 
|--
  “ ((Znth 0 nums_l 0) = (min_subarray_prefix (1) (nums_l))) ” 
  &&  “ ((Znth 0 nums_l 0) = (min_suffix_prefix (1) (nums_l))) ”
  &&  emp
).

Definition p114_minSubArraySum_entail_wit_1_split_goal_1 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  ((Znth 0 nums_l 0) = (min_subarray_prefix (1) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_1_split_goal_2 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  ((Znth 0 nums_l 0) = (min_suffix_prefix (1) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) < min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ ((current + (Znth i nums_l 0) ) = (min_suffix_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ ((current + (Znth i nums_l 0) ) = (min_subarray_prefix ((i + 1 )) (nums_l))) ”
  &&  (LongArray.full nums_pre nums_size_pre nums_l )
) \/
(
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) < min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  TT && emp 
|--
  “ ((current + (Znth i nums_l 0) ) = (min_subarray_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ ((current + (Znth i nums_l 0) ) = (min_suffix_prefix ((i + 1 )) (nums_l))) ”
  &&  emp
).

Definition p114_minSubArraySum_entail_wit_2_1_split_goal_1 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) < min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((current + (Znth i nums_l 0) ) = (min_subarray_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_1_split_goal_2 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) < min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((current + (Znth i nums_l 0) ) = (min_suffix_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_2 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) < min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ ((Znth i nums_l 0) = (min_suffix_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ ((Znth i nums_l 0) = (min_subarray_prefix ((i + 1 )) (nums_l))) ”
  &&  (LongArray.full nums_pre nums_size_pre nums_l )
) \/
(
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) < min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  TT && emp 
|--
  “ ((Znth i nums_l 0) = (min_subarray_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ ((Znth i nums_l 0) = (min_suffix_prefix ((i + 1 )) (nums_l))) ”
  &&  emp
).

Definition p114_minSubArraySum_entail_wit_2_2_split_goal_1 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) < min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((Znth i nums_l 0) = (min_subarray_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_2_split_goal_2 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) < min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((Znth i nums_l 0) = (min_suffix_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_3 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) >= min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ ((current + (Znth i nums_l 0) ) = (min_suffix_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ (min = (min_subarray_prefix ((i + 1 )) (nums_l))) ”
  &&  (LongArray.full nums_pre nums_size_pre nums_l )
) \/
(
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) >= min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  TT && emp 
|--
  “ (min = (min_subarray_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ ((current + (Znth i nums_l 0) ) = (min_suffix_prefix ((i + 1 )) (nums_l))) ”
  &&  emp
).

Definition p114_minSubArraySum_entail_wit_2_3_split_goal_1 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) >= min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (min = (min_subarray_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_3_split_goal_2 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((current + (Znth i nums_l 0) ) >= min)) (PreH2 : (current < 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((current + (Znth i nums_l 0) ) = (min_suffix_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_4 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) >= min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nums_size_pre) ” 
  &&  “ ((Znth i nums_l 0) = (min_suffix_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ (min = (min_subarray_prefix ((i + 1 )) (nums_l))) ”
  &&  (LongArray.full nums_pre nums_size_pre nums_l )
) \/
(
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) >= min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  TT && emp 
|--
  “ (min = (min_subarray_prefix ((i + 1 )) (nums_l))) ” 
  &&  “ ((Znth i nums_l 0) = (min_suffix_prefix ((i + 1 )) (nums_l))) ”
  &&  emp
).

Definition p114_minSubArraySum_entail_wit_2_4_split_goal_1 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) >= min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (min = (min_subarray_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_entail_wit_2_4_split_goal_2 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : ((Znth i nums_l 0) >= min)) (PreH2 : (current >= 0)) (PreH3 : (i < nums_size_pre)) (PreH4 : (1 <= nums_size_pre)) (PreH5 : (nums_size_pre < INT_MAX)) (PreH6 : (nums_size_pre = (Zlength (nums_l)))) (PreH7 : (problem_114_pre nums_l )) (PreH8 : (kadane_int64_range nums_l )) (PreH9 : (1 <= i)) (PreH10 : (i <= nums_size_pre)) (PreH11 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH12 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  ((Znth i nums_l 0) = (min_suffix_prefix ((i + 1 )) (nums_l)))
.

Definition p114_minSubArraySum_return_wit_1 := 
(
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (1 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (nums_l)))) (PreH5 : (problem_114_pre nums_l )) (PreH6 : (kadane_int64_range nums_l )) (PreH7 : (1 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH10 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (problem_114_spec nums_l min ) ”
  &&  (LongArray.full nums_pre nums_size_pre nums_l )
) \/
(
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (1 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (nums_l)))) (PreH5 : (problem_114_pre nums_l )) (PreH6 : (kadane_int64_range nums_l )) (PreH7 : (1 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH10 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  TT && emp 
|--
  “ (problem_114_spec nums_l min ) ”
  &&  emp
).

Definition p114_minSubArraySum_return_wit_1_split_goal_1 := 
forall (nums_size_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (i >= nums_size_pre)) (PreH2 : (1 <= nums_size_pre)) (PreH3 : (nums_size_pre < INT_MAX)) (PreH4 : (nums_size_pre = (Zlength (nums_l)))) (PreH5 : (problem_114_pre nums_l )) (PreH6 : (kadane_int64_range nums_l )) (PreH7 : (1 <= i)) (PreH8 : (i <= nums_size_pre)) (PreH9 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH10 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (problem_114_spec nums_l min )
.

Definition p114_minSubArraySum_partial_solve_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ”
  &&  (((nums_pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 nums_l 0))
  **  (LongArray.missing_i nums_pre 0 0 nums_size_pre nums_l )
.

Definition p114_minSubArraySum_partial_solve_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (PreH1 : (1 <= nums_size_pre)) (PreH2 : (nums_size_pre < INT_MAX)) (PreH3 : (nums_size_pre = (Zlength (nums_l)))) (PreH4 : (problem_114_pre nums_l )) (PreH5 : (kadane_int64_range nums_l )) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ”
  &&  (((nums_pre + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 nums_l 0))
  **  (LongArray.missing_i nums_pre 0 0 nums_size_pre nums_l )
.

Definition p114_minSubArraySum_partial_solve_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (current < 0)) (PreH2 : (i < nums_size_pre)) (PreH3 : (1 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (nums_l)))) (PreH6 : (problem_114_pre nums_l )) (PreH7 : (kadane_int64_range nums_l )) (PreH8 : (1 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH11 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (current < 0) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (current = (min_suffix_prefix (i) (nums_l))) ” 
  &&  “ (min = (min_subarray_prefix (i) (nums_l))) ”
  &&  (((nums_pre + (i * sizeof(INT64)))) # Int64  |-> (Znth i nums_l 0))
  **  (LongArray.missing_i nums_pre i 0 nums_size_pre nums_l )
.

Definition p114_minSubArraySum_partial_solve_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (nums_l: (@list Z)) (min: Z) (current: Z) (i: Z) (PreH1 : (current >= 0)) (PreH2 : (i < nums_size_pre)) (PreH3 : (1 <= nums_size_pre)) (PreH4 : (nums_size_pre < INT_MAX)) (PreH5 : (nums_size_pre = (Zlength (nums_l)))) (PreH6 : (problem_114_pre nums_l )) (PreH7 : (kadane_int64_range nums_l )) (PreH8 : (1 <= i)) (PreH9 : (i <= nums_size_pre)) (PreH10 : (current = (min_suffix_prefix (i) (nums_l)))) (PreH11 : (min = (min_subarray_prefix (i) (nums_l)))) ,
  (LongArray.full nums_pre nums_size_pre nums_l )
|--
  “ (current >= 0) ” 
  &&  “ (i < nums_size_pre) ” 
  &&  “ (1 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (nums_size_pre = (Zlength (nums_l))) ” 
  &&  “ (problem_114_pre nums_l ) ” 
  &&  “ (kadane_int64_range nums_l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= nums_size_pre) ” 
  &&  “ (current = (min_suffix_prefix (i) (nums_l))) ” 
  &&  “ (min = (min_subarray_prefix (i) (nums_l))) ”
  &&  (((nums_pre + (i * sizeof(INT64)))) # Int64  |-> (Znth i nums_l 0))
  **  (LongArray.missing_i nums_pre i 0 nums_size_pre nums_l )
.

Module Type VC_Correct.

Include long_array_Strategy_Correct.

Axiom proof_of_p114_minSubArraySum_safety_wit_1 : p114_minSubArraySum_safety_wit_1.
Axiom proof_of_p114_minSubArraySum_safety_wit_2 : p114_minSubArraySum_safety_wit_2.
Axiom proof_of_p114_minSubArraySum_safety_wit_3 : p114_minSubArraySum_safety_wit_3.
Axiom proof_of_p114_minSubArraySum_safety_wit_4 : p114_minSubArraySum_safety_wit_4.
Axiom proof_of_p114_minSubArraySum_safety_wit_5 : p114_minSubArraySum_safety_wit_5.
Axiom proof_of_p114_minSubArraySum_safety_wit_6 : p114_minSubArraySum_safety_wit_6.
Axiom proof_of_p114_minSubArraySum_safety_wit_7 : p114_minSubArraySum_safety_wit_7.
Axiom proof_of_p114_minSubArraySum_safety_wit_8 : p114_minSubArraySum_safety_wit_8.
Axiom proof_of_p114_minSubArraySum_safety_wit_9 : p114_minSubArraySum_safety_wit_9.
Axiom proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Axiom proof_of_p114_minSubArraySum_entail_wit_2_1 : p114_minSubArraySum_entail_wit_2_1.
Axiom proof_of_p114_minSubArraySum_entail_wit_2_2 : p114_minSubArraySum_entail_wit_2_2.
Axiom proof_of_p114_minSubArraySum_entail_wit_2_3 : p114_minSubArraySum_entail_wit_2_3.
Axiom proof_of_p114_minSubArraySum_entail_wit_2_4 : p114_minSubArraySum_entail_wit_2_4.
Axiom proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Axiom proof_of_p114_minSubArraySum_partial_solve_wit_1 : p114_minSubArraySum_partial_solve_wit_1.
Axiom proof_of_p114_minSubArraySum_partial_solve_wit_2 : p114_minSubArraySum_partial_solve_wit_2.
Axiom proof_of_p114_minSubArraySum_partial_solve_wit_3 : p114_minSubArraySum_partial_solve_wit_3.
Axiom proof_of_p114_minSubArraySum_partial_solve_wit_4 : p114_minSubArraySum_partial_solve_wit_4.

End VC_Correct.
