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
Require Import p136_largest_smallest_integers.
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

(*----- Function p136_largest_smallest_integers -----*)

Definition p136_largest_smallest_integers_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = lst_size_pre) ”
  &&  ((( &( "minpos" ) )) # Int  |->_)
  **  ((( &( "maxneg" ) )) # Int  |-> 0)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = lst_size_pre) ”
  &&  ((( &( "maxneg" ) )) # Int  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = lst_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "minpos" ) )) # Int  |-> 0)
  **  ((( &( "maxneg" ) )) # Int  |-> 0)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) <= maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) <= maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ False ”
.

Definition p136_largest_smallest_integers_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ False ”
.

Definition p136_largest_smallest_integers_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > 0) ” 
  &&  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ False ”
.

Definition p136_largest_smallest_integers_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) >= minpos) ” 
  &&  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ ((Znth i lv 0) <= maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) < minpos) ” 
  &&  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> (Znth i lv 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (minpos = 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> (Znth i lv 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p136_largest_smallest_integers_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p136_largest_smallest_integers_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p136_largest_smallest_integers_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p136_largest_smallest_integers_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> maxneg)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p136_largest_smallest_integers_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ (0 = (Zlength (l1))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 0 ) ” 
  &&  “ (SmallestPositiveOrZero l1 0 ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ (minpos = 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 (Znth i lv 0) ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i lv 0) < minpos) ” 
  &&  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 (Znth i lv 0) ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 (Znth i lv 0) ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 (Znth i lv 0) ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i lv 0) <= 0) ” 
  &&  “ ((Znth i lv 0) <= maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_entail_wit_2_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i lv 0) >= minpos) ” 
  &&  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1_2 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1_2 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((retval_2 + (1 * sizeof(INT) ) )) # Int  |-> minpos)
  **  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> maxneg)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  EX (out_data: Z)  (b: Z)  (a: Z) ,
  “ (LargestNegativeOrZero lv a ) ” 
  &&  “ (SmallestPositiveOrZero lv b ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full out_data 2 (cons (a) ((cons (b) (nil)))) )
.

Definition p136_largest_smallest_integers_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) <= maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) <= maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) > maxneg) ” 
  &&  “ (maxneg <> 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (maxneg = 0) ” 
  &&  “ ((Znth i lv 0) < 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (minpos = 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (minpos = 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i lv 0) < minpos) ” 
  &&  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) < minpos) ” 
  &&  “ (minpos <> 0) ” 
  &&  “ ((Znth i lv 0) > 0) ” 
  &&  “ ((Znth i lv 0) >= 0) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_13_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxneg" ) )) # Int  |-> maxneg)
  **  ((( &( "minpos" ) )) # Int  |-> minpos)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ”
.

Definition p136_largest_smallest_integers_partial_solve_wit_13_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (2 >= 0) ” 
  &&  “ (2 < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_13 := p136_largest_smallest_integers_partial_solve_wit_13_pure -> p136_largest_smallest_integers_partial_solve_wit_13_aux.

Definition p136_largest_smallest_integers_partial_solve_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (IntArray.undef_full retval_2 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full lst_pre lst_size_pre lv )
.

Definition p136_largest_smallest_integers_partial_solve_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (minpos: Z) (maxneg: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> maxneg)
  **  (IntArray.undef_seg retval_2 1 2 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (LargestNegativeOrZero l1 maxneg ) ” 
  &&  “ (SmallestPositiveOrZero l1 minpos ) ”
  &&  (((retval_2 + (1 * sizeof(INT) ) )) # Int  |->_)
  **  (((retval_2 + (0 * sizeof(INT) ) )) # Int  |-> maxneg)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2)
  **  (IntArray.full lst_pre lst_size_pre lv )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p136_largest_smallest_integers_safety_wit_1 : p136_largest_smallest_integers_safety_wit_1.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_2 : p136_largest_smallest_integers_safety_wit_2.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_3 : p136_largest_smallest_integers_safety_wit_3.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_4 : p136_largest_smallest_integers_safety_wit_4.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_5 : p136_largest_smallest_integers_safety_wit_5.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_6 : p136_largest_smallest_integers_safety_wit_6.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_7 : p136_largest_smallest_integers_safety_wit_7.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_8 : p136_largest_smallest_integers_safety_wit_8.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_9 : p136_largest_smallest_integers_safety_wit_9.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_10 : p136_largest_smallest_integers_safety_wit_10.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_11 : p136_largest_smallest_integers_safety_wit_11.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_12 : p136_largest_smallest_integers_safety_wit_12.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_13 : p136_largest_smallest_integers_safety_wit_13.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_14 : p136_largest_smallest_integers_safety_wit_14.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_15 : p136_largest_smallest_integers_safety_wit_15.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_16 : p136_largest_smallest_integers_safety_wit_16.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_17 : p136_largest_smallest_integers_safety_wit_17.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_18 : p136_largest_smallest_integers_safety_wit_18.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_19 : p136_largest_smallest_integers_safety_wit_19.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_20 : p136_largest_smallest_integers_safety_wit_20.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_21 : p136_largest_smallest_integers_safety_wit_21.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_22 : p136_largest_smallest_integers_safety_wit_22.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_23 : p136_largest_smallest_integers_safety_wit_23.
Axiom proof_of_p136_largest_smallest_integers_safety_wit_24 : p136_largest_smallest_integers_safety_wit_24.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Axiom proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Axiom proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_1 : p136_largest_smallest_integers_partial_solve_wit_1.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_2 : p136_largest_smallest_integers_partial_solve_wit_2.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_3 : p136_largest_smallest_integers_partial_solve_wit_3.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_4 : p136_largest_smallest_integers_partial_solve_wit_4.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_5 : p136_largest_smallest_integers_partial_solve_wit_5.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_6 : p136_largest_smallest_integers_partial_solve_wit_6.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_7 : p136_largest_smallest_integers_partial_solve_wit_7.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_8 : p136_largest_smallest_integers_partial_solve_wit_8.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_9 : p136_largest_smallest_integers_partial_solve_wit_9.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_10 : p136_largest_smallest_integers_partial_solve_wit_10.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_11 : p136_largest_smallest_integers_partial_solve_wit_11.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_12 : p136_largest_smallest_integers_partial_solve_wit_12.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_13_pure : p136_largest_smallest_integers_partial_solve_wit_13_pure.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_13 : p136_largest_smallest_integers_partial_solve_wit_13.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_14 : p136_largest_smallest_integers_partial_solve_wit_14.
Axiom proof_of_p136_largest_smallest_integers_partial_solve_wit_15 : p136_largest_smallest_integers_partial_solve_wit_15.

End VC_Correct.
