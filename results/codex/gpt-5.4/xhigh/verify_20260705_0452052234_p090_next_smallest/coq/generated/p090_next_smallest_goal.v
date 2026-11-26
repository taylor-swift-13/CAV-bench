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

(*----- Function p090_next_smallest -----*)

Definition p090_next_smallest_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p090_next_smallest_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_5 := 
forall (input_l: (@list Z)) (i: Z) (lst_size: Z) (lst: Z) ,
  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_6 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> idx)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((idx - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (idx - 1 )) ”
.

Definition p090_next_smallest_safety_wit_7 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> idx)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_safety_wit_8 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ ((Znth idx sorted_l 0) = (Znth (idx - 1 ) sorted_l 0)) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> idx)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((idx + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition p090_next_smallest_safety_wit_9 := 
forall (input_l: (@list Z)) (sorted_l: (@list Z)) (idx: Z) (lst_size: Z) (lst: Z) ,
  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (idx >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ” 
  &&  “ (problem_90_spec input_l (-1) ) ”
  &&  ((( &( "i" ) )) # Int  |-> idx)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size sorted_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p090_next_smallest_safety_wit_10 := 
forall (input_l: (@list Z)) (sorted_l: (@list Z)) (idx: Z) (lst_size: Z) (lst: Z) ,
  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (idx >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ” 
  &&  “ (problem_90_spec input_l (-1) ) ”
  &&  ((( &( "i" ) )) # Int  |-> idx)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size sorted_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p090_next_smallest_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre > 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 = 1) ” 
  &&  “ (1 < lst_size_pre) ” 
  &&  “ (lst_pre <> 0) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
  &&  (IntArray.seg lst_pre 0 lst_size_pre input_l )
  **  (IntArray.undef_seg lst_pre lst_size_pre lst_size_pre )
.

Definition p090_next_smallest_entail_wit_2 := 
forall (input_l: (@list Z)) (i: Z) (lst_size: Z) (lst: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) ,
  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (lst_size = (Zlength (sorted_full_l))) ” 
  &&  “ ((sublist (0) (lst_size) (sorted_full_l)) = sorted_l_2) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  (IntArray.full lst lst_size sorted_full_l )
|--
  EX (sorted_l: (@list Z)) ,
  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ”
  &&  (IntArray.full lst lst_size sorted_l )
.

Definition p090_next_smallest_entail_wit_3 := 
forall (input_l: (@list Z)) (sorted_l_2: (@list Z)) (i: Z) (lst_size: Z) (lst: Z) ,
  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l_2 lst_size ) ”
  &&  (IntArray.full lst lst_size sorted_l_2 )
|--
  EX (sorted_l: (@list Z)) ,
  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ (no_distinct_prefix i sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
.

Definition p090_next_smallest_entail_wit_4 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ ((Znth idx sorted_l 0) <> (Znth (idx - 1 ) sorted_l 0)) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  EX (sorted_l_2: (@list Z)) ,
  “ ((Znth idx sorted_l 0) = (Znth (idx) (sorted_l_2) (0))) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l_2 lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l_2 ) ” 
  &&  “ ((Znth (idx) (sorted_l_2) (0)) <> (Znth ((idx - 1 )) (sorted_l_2) (0))) ” 
  &&  “ (problem_90_spec input_l (Znth idx sorted_l 0) ) ”
  &&  (IntArray.full lst lst_size sorted_l_2 )
.

Definition p090_next_smallest_entail_wit_5 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l_2: (@list Z)) (lst_size: Z) ,
  “ ((Znth idx sorted_l_2 0) = (Znth (idx - 1 ) sorted_l_2 0)) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l_2 lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l_2 ) ”
  &&  (IntArray.full lst lst_size sorted_l_2 )
|--
  EX (sorted_l: (@list Z)) ,
  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= (idx + 1 )) ” 
  &&  “ ((idx + 1 ) <= lst_size) ” 
  &&  “ (no_distinct_prefix (idx + 1 ) sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
.

Definition p090_next_smallest_entail_wit_6 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l_2: (@list Z)) (lst_size: Z) ,
  “ (idx >= lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l_2))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l_2 lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l_2 ) ”
  &&  (IntArray.full lst lst_size sorted_l_2 )
|--
  EX (sorted_l: (@list Z)) ,
  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (idx >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ” 
  &&  “ (problem_90_spec input_l (-1) ) ”
  &&  (IntArray.full lst lst_size sorted_l )
.

Definition p090_next_smallest_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (idx: Z) (lst_size: Z) (lst: Z) ,
  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (idx >= lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ” 
  &&  “ (problem_90_spec input_l (-1) ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  EX (final_l: (@list Z)) ,
  “ (problem_90_spec input_l (-1) ) ” 
  &&  “ (lst_size_pre = (Zlength (final_l))) ”
  &&  (IntArray.full lst_pre lst_size_pre final_l )
.

Definition p090_next_smallest_return_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (idx: Z) (candidate: Z) (lst_size: Z) (lst: Z) ,
  “ (candidate = (Znth (idx) (sorted_l) (0))) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ” 
  &&  “ ((Znth (idx) (sorted_l) (0)) <> (Znth ((idx - 1 )) (sorted_l) (0))) ” 
  &&  “ (problem_90_spec input_l candidate ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  EX (final_l: (@list Z)) ,
  “ (problem_90_spec input_l candidate ) ” 
  &&  “ (lst_size_pre = (Zlength (final_l))) ”
  &&  (IntArray.full lst_pre lst_size_pre final_l )
.

Definition p090_next_smallest_return_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (lst_size_pre <= 1) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ ((lst_size_pre > 1) -> (lst_pre <> 0)) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_90_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  EX (final_l: (@list Z)) ,
  “ (problem_90_spec input_l (-1) ) ” 
  &&  “ (lst_size_pre = (Zlength (final_l))) ”
  &&  (IntArray.full lst_pre lst_size_pre final_l )
.

Definition p090_next_smallest_partial_solve_wit_1_pure := 
forall (input_l: (@list Z)) (i: Z) (lst_size: Z) (lst: Z) ,
  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
|--
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
.

Definition p090_next_smallest_partial_solve_wit_1_aux := 
forall (input_l: (@list Z)) (i: Z) (lst_size: Z) (lst: Z) ,
  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
|--
  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (i = 1) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst <> 0) ” 
  &&  “ (lst_size = (Zlength (input_l))) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ”
  &&  (IntArray.seg lst 0 lst_size input_l )
  **  (IntArray.undef_seg lst lst_size lst_size )
.

Definition p090_next_smallest_partial_solve_wit_1 := p090_next_smallest_partial_solve_wit_1_pure -> p090_next_smallest_partial_solve_wit_1_aux.

Definition p090_next_smallest_partial_solve_wit_2 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (((lst + (idx * sizeof(INT) ) )) # Int  |-> (Znth idx sorted_l 0))
  **  (IntArray.missing_i lst idx 0 lst_size sorted_l )
.

Definition p090_next_smallest_partial_solve_wit_3 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (((lst + ((idx - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (idx - 1 ) sorted_l 0))
  **  (IntArray.missing_i lst (idx - 1 ) 0 lst_size sorted_l )
.

Definition p090_next_smallest_partial_solve_wit_4 := 
forall (input_l: (@list Z)) (lst: Z) (idx: Z) (sorted_l: (@list Z)) (lst_size: Z) ,
  “ ((Znth idx sorted_l 0) <> (Znth (idx - 1 ) sorted_l 0)) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (IntArray.full lst lst_size sorted_l )
|--
  “ ((Znth idx sorted_l 0) <> (Znth (idx - 1 ) sorted_l 0)) ” 
  &&  “ (idx < lst_size) ” 
  &&  “ (1 < lst_size) ” 
  &&  “ (lst_size = (Zlength (sorted_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (next_smallest_sorted_bridge input_l sorted_l lst_size ) ” 
  &&  “ (1 <= idx) ” 
  &&  “ (idx <= lst_size) ” 
  &&  “ (no_distinct_prefix idx sorted_l ) ”
  &&  (((lst + (idx * sizeof(INT) ) )) # Int  |-> (Znth idx sorted_l 0))
  **  (IntArray.missing_i lst idx 0 lst_size sorted_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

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
Axiom proof_of_p090_next_smallest_entail_wit_4 : p090_next_smallest_entail_wit_4.
Axiom proof_of_p090_next_smallest_entail_wit_5 : p090_next_smallest_entail_wit_5.
Axiom proof_of_p090_next_smallest_entail_wit_6 : p090_next_smallest_entail_wit_6.
Axiom proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Axiom proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Axiom proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Axiom proof_of_p090_next_smallest_partial_solve_wit_1_pure : p090_next_smallest_partial_solve_wit_1_pure.
Axiom proof_of_p090_next_smallest_partial_solve_wit_1 : p090_next_smallest_partial_solve_wit_1.
Axiom proof_of_p090_next_smallest_partial_solve_wit_2 : p090_next_smallest_partial_solve_wit_2.
Axiom proof_of_p090_next_smallest_partial_solve_wit_3 : p090_next_smallest_partial_solve_wit_3.
Axiom proof_of_p090_next_smallest_partial_solve_wit_4 : p090_next_smallest_partial_solve_wit_4.

End VC_Correct.
