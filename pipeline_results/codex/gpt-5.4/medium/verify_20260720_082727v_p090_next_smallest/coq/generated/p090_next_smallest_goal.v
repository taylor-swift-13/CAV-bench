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
Require Import p090_next_smallest.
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

(*----- Function p090_next_smallest -----*)

Definition p090_next_smallest_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p090_next_smallest_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) ,
  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full lst_pre lst_size_pre out_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p090_next_smallest_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ ((Znth i out_l 0) = (Znth (i - 1 ) out_l 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p090_next_smallest_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full lst_pre lst_size_pre out_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p090_next_smallest_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full lst_pre lst_size_pre out_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (lst_size_pre > 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p090_next_smallest_entail_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_int_array_spec l lst_size_pre 1 out_l_2 ) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 1)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
.

Definition p090_next_smallest_entail_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) ,
  “ ((Znth i out_l_2 0) = (Znth (i - 1 ) out_l_2 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l_2 0) = (Znth 0 out_l_2 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
.

Definition p090_next_smallest_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l_2 0) = (Znth 0 out_l_2 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ (p090_next_smallest_spec l (-1) ) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
.

Definition p090_next_smallest_return_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) ,
  “ ((Znth i out_l_2 0) <> (Znth (i - 1 ) out_l_2 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l_2 0) = (Znth 0 out_l_2 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ (p090_next_smallest_spec l (Znth i out_l_2 0) ) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
.

Definition p090_next_smallest_return_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  EX (out_l: (@list Z)) ,
  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ (p090_next_smallest_spec l (-1) ) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
.

Definition p090_next_smallest_partial_solve_wit_1_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = lst_size_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
.

Definition p090_next_smallest_partial_solve_wit_1_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) ,
  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = lst_size_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre l )
.

Definition p090_next_smallest_partial_solve_wit_1 := p090_next_smallest_partial_solve_wit_1_pure -> p090_next_smallest_partial_solve_wit_1_aux.

Definition p090_next_smallest_partial_solve_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i out_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre out_l )
.

Definition p090_next_smallest_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (((lst_pre + ((i - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (i - 1 ) out_l 0))
  **  (IntArray.missing_i lst_pre (i - 1 ) 0 lst_size_pre out_l )
.

Definition p090_next_smallest_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) ,
  “ ((Znth i out_l 0) <> (Znth (i - 1 ) out_l 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (IntArray.full lst_pre lst_size_pre out_l )
|--
  “ ((Znth i out_l 0) <> (Znth (i - 1 ) out_l 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (l)) = lst_size_pre) ” 
  &&  “ (sort_int_array_spec l lst_size_pre 1 out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k out_l 0) = (Znth 0 out_l 0))) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i out_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre out_l )
.

Definition sort_int_array_derive_call_spec_by_low_level_spec := 
forall (ascending_pre: Z) (size_pre: Z) (init_size_pre: Z) (array_pre: Z) (l0_call_spec: (@list Z)) ,
  “ (0 <= init_size_pre) ” 
  &&  “ (init_size_pre <= INT_MAX) ” 
  &&  “ (size_pre = init_size_pre) ” 
  &&  “ (ascending_pre = 1) ” 
  &&  “ ((Zlength (l0_call_spec)) = init_size_pre) ”
  &&  (IntArray.full array_pre init_size_pre l0_call_spec )
|--
EX (l0_low_level_spec: (@list Z)) ,
  ((“ (0 <= size_pre) ” 
  &&  “ (size_pre <= init_size_pre) ” 
  &&  “ (init_size_pre <= INT_MAX) ” 
  &&  “ (ascending_pre = 0) ” 
  &&  “ ((Zlength (l0_low_level_spec)) = init_size_pre) ”
  &&  (IntArray.full array_pre init_size_pre l0_low_level_spec ))
  ||
  (“ (0 <= size_pre) ” 
  &&  “ (size_pre <= init_size_pre) ” 
  &&  “ (init_size_pre <= INT_MAX) ” 
  &&  “ (ascending_pre = 1) ” 
  &&  “ ((Zlength (l0_low_level_spec)) = init_size_pre) ”
  &&  (IntArray.full array_pre init_size_pre l0_low_level_spec )))
  **
  ((EX out_l_2,
  “ (sort_int_array_spec l0_low_level_spec size_pre ascending_pre out_l_2 ) ”
  &&  (IntArray.full array_pre init_size_pre out_l_2 ))
  -*
  (EX out_l,
  “ (sort_int_array_spec l0_call_spec init_size_pre 1 out_l ) ”
  &&  (IntArray.full array_pre init_size_pre out_l )))
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p090_next_smallest_safety_wit_1 : p090_next_smallest_safety_wit_1.
Axiom proof_of_p090_next_smallest_safety_wit_2 : p090_next_smallest_safety_wit_2.
Axiom proof_of_p090_next_smallest_safety_wit_3 : p090_next_smallest_safety_wit_3.
Axiom proof_of_p090_next_smallest_safety_wit_4 : p090_next_smallest_safety_wit_4.
Axiom proof_of_p090_next_smallest_safety_wit_5 : p090_next_smallest_safety_wit_5.
Axiom proof_of_p090_next_smallest_safety_wit_6 : p090_next_smallest_safety_wit_6.
Axiom proof_of_p090_next_smallest_safety_wit_7 : p090_next_smallest_safety_wit_7.
Axiom proof_of_p090_next_smallest_safety_wit_8 : p090_next_smallest_safety_wit_8.
Axiom proof_of_p090_next_smallest_safety_wit_9 : p090_next_smallest_safety_wit_9.
Axiom proof_of_p090_next_smallest_safety_wit_10 : p090_next_smallest_safety_wit_10.
Axiom proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Axiom proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Axiom proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Axiom proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Axiom proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Axiom proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Axiom proof_of_p090_next_smallest_partial_solve_wit_1_pure : p090_next_smallest_partial_solve_wit_1_pure.
Axiom proof_of_p090_next_smallest_partial_solve_wit_1 : p090_next_smallest_partial_solve_wit_1.
Axiom proof_of_p090_next_smallest_partial_solve_wit_2 : p090_next_smallest_partial_solve_wit_2.
Axiom proof_of_p090_next_smallest_partial_solve_wit_3 : p090_next_smallest_partial_solve_wit_3.
Axiom proof_of_p090_next_smallest_partial_solve_wit_4 : p090_next_smallest_partial_solve_wit_4.
Axiom proof_of_sort_int_array_derive_call_spec_by_low_level_spec : sort_int_array_derive_call_spec_by_low_level_spec.

End VC_Correct.
